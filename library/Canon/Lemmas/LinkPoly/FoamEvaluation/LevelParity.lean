/-
The parity of the surfaces that a colouring cuts out below a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.Selection

/-!
# Surfaces below a web

In a closed stack the part of a surface of a colouring below the middle web is bounded by the
circles that the colouring cuts out of that web, so its Euler characteristic has the parity of
their number.

* `GlFoam.PlaneWeb.circlesOf`: the number of circles formed by some segments.
* `GlFoam.PlaneWeb.IsColouring.eulerOf_monochrome`: the circles of one colour have Euler
  characteristic zero.
* `GlFoam.FoamBetween.even_eulerChar_monochrome_add_circlesOf`,
  `GlFoam.FoamBetween.even_eulerChar_bichrome_add_circlesOf`: the parity.
-/

namespace GlFoam

open Triangulation Foam.IsUnitCycle

namespace PlaneWeb

/-- The number of circles, or connected pieces, formed by some segments of a web. -/
noncomputable def circlesOf (Γ : PlaneWeb) (S : Finset (Fin Γ.numEdges)) : ℕ :=
  Nat.card (Quot fun e e' : ↥S =>
    ∃ p, (Γ.tail e.1 = p ∨ Γ.head e.1 = p) ∧ (Γ.tail e'.1 = p ∨ Γ.head e'.1 = p))

variable {Γ : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- The segments of one colour form closed curves. -/
theorem IsColouring.eulerOf_monochrome (h : Γ.IsColouring γ) (i : Fin N) :
    Γ.eulerOf (Finset.univ.filter fun e => i ∈ γ e) = 0 := by
  set S := Finset.univ.filter fun e => i ∈ γ e with hS
  have hmem : ∀ e, e ∈ S ↔ i ∈ γ e := fun e => by simp [hS]
  have heq : S.image Γ.tail = S.image Γ.head := by
    ext p
    simp only [Finset.mem_image, hmem, and_comm (b := _ = p)]
    exact (h.2.2.2 p i).symm
  have hinj : Set.InjOn Γ.tail (S : Set (Fin Γ.numEdges)) := fun e he e' he' hee => by
    by_contra hne
    exact Finset.disjoint_left.1 (h.2.2.1 e e' hne hee) ((hmem e).1 he) ((hmem e').1 he')
  rw [eulerOf, ← heq, Finset.union_idempotent, Finset.card_image_of_injOn hinj, sub_self]

/-- A point where one of two colours alone leaves is not one where the other alone arrives. -/
theorem IsColouring.tail_ne_head_of_bichrome (h : Γ.IsColouring γ) {i j : Fin N}
    {e e' : Fin Γ.numEdges} (hi : i ∈ γ e) (hj : j ∉ γ e) (hj' : j ∈ γ e') (hi' : i ∉ γ e') :
    Γ.tail e ≠ Γ.head e' := by
  intro hp
  obtain ⟨a, ha, hia⟩ := (h.2.2.2 (Γ.tail e) i).2 ⟨e, rfl, hi⟩
  obtain ⟨b, hb, hjb⟩ := (h.2.2.2 (Γ.tail e) j).1 ⟨e', hp.symm, hj'⟩
  have hsub : ({e, e', a, b} : Finset (Fin Γ.numEdges)) ⊆ Γ.segmentsThrough (Γ.tail e) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [mem_segmentsThrough.2 (Or.inl rfl), mem_segmentsThrough.2 (Or.inr hp.symm),
      mem_segmentsThrough.2 (Or.inr ha), mem_segmentsThrough.2 (Or.inl hb)]
  have hne := Γ.tail_ne_head
  have h4 : ({e, e', a, b} : Finset (Fin Γ.numEdges)).card = 4 := by
    have h1 : e ≠ e' := fun x => hi' (x ▸ hi)
    have h2 : e ≠ a := fun x => hne a ((x ▸ rfl : Γ.tail a = Γ.tail e).trans ha.symm)
    have h3 : e ≠ b := fun x => hj (x ▸ hjb)
    have h5 : e' ≠ a := fun x => hi' (x ▸ hia)
    have h6 : e' ≠ b := fun x => hne b (hb.trans ((x ▸ hp : Γ.tail e = Γ.head b)))
    have h7 : a ≠ b := fun x => hne b (hb.trans ((x ▸ ha : Γ.head b = Γ.tail e).symm))
    simp [h1, h2, h3, h5, h6, h7]
  have hc := Finset.card_le_card hsub
  rcases card_segmentsThrough (mem_segmentsThrough.2 (Or.inl rfl) :
    e ∈ Γ.segmentsThrough (Γ.tail e)) with hc' | hc' <;> omega

end PlaneWeb

namespace FoamBetween

variable {Γ : PlaneWeb} {N : ℕ} (F : FoamBetween PlaneWeb.empty Γ)
  (G : FoamBetween Γ PlaneWeb.empty) (c : Colouring N (F.stack G).toFoam)

/-- The part below the middle web of the surface of a unit cycle that reads the pigments has the
parity of its circles in that web. -/
theorem even_eulerChar_lower (f : Finset (Fin N) → ℤ)
    (hw : (F.stack G).toFoam.IsUnitCycle fun t => f (c.pigments t))
    (hout : Set.InjOn
      (fun e => if 0 < f (F.topPigments (F.lowerColouring G c) e) then Γ.tail e else Γ.head e)
      {e | f (F.topPigments (F.lowerColouring G c) e) ≠ 0})
    (hin : Set.InjOn
      (fun e => if 0 < f (F.topPigments (F.lowerColouring G c) e) then Γ.head e else Γ.tail e)
      {e | f (F.topPigments (F.lowerColouring G c) e) ≠ 0}) :
    Even (eulerChar F.vertex
        (Finset.univ.filter fun t => f ((F.lowerColouring G c).pigments t) ≠ 0) +
      Γ.circlesOf (Finset.univ.filter fun e =>
        f (F.topPigments (F.lowerColouring G c) e) ≠ 0)) := by
  set a := F.lowerColouring G c
  set w := fun t => f (c.pigments t) with hwdef
  set A₁ := Finset.univ.filter fun t => f (a.pigments t) ≠ 0 with hA₁
  set S := Finset.univ.filter fun e => f (F.topPigments a e) ≠ 0 with hS
  let castL : Fin F.numTriangles ↪ Fin (F.numTriangles + G.numTriangles) :=
    ⟨Fin.castAdd G.numTriangles, Fin.castAdd_injective _ _⟩
  let side : Fin Γ.numEdges → Fin (F.numTriangles + G.numTriangles) × Fin 3 :=
    fun e => F.lowerSide G (F.topSide e)
  have wlow : ∀ u : Fin F.numTriangles × Fin 3, w (F.lowerSide G u).1 = f (a.pigments u.1) :=
    fun u => congrArg f (pigments_castAdd F G c u.1)
  have mem : ∀ u : Fin F.numTriangles × Fin 3,
      (F.lowerSide G u).1 ∈ A₁.map castL ↔ f (a.pigments u.1) ≠ 0 := fun u => by
    show castL u.1 ∈ A₁.map castL ↔ _
    simp [hA₁]
  have hF := isClosed_stack F G
  have bd : ∀ s, IsPartBoundary (F.stack G).toFoam (A₁.map castL) s ↔ ∃ e ∈ S, side e = s := by
    intro s
    constructor
    · obtain ⟨s₁, k⟩ := s
      rintro ⟨hs, hu⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hs
      have h0 : f (a.pigments t) ≠ 0 := (mem (t, k)).1 hs
      by_cases hplane : (tail F.vertex (t, k)).2 = 1 ∧ (head F.vertex (t, k)).2 = 1
      · obtain ⟨e, he⟩ := F.exists_topSide.choose_spec.2.1 (t, k) hplane.1 hplane.2
        have he' : (t, k) = F.topSide e := he
        refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          (congrArg (F.lowerSide G) he').symm⟩
        show f (a.pigments (F.topSide e).1) ≠ 0
        rw [← he']
        exact h0
      · obtain ⟨r, hne, hr0, hr, -⟩ := exists_partner hF hw
          (s := F.lowerSide G (t, k)) (by show w _ ≠ 0; rw [wlow]; exact h0)
        have hmem : r ∈ sidesAlong (F.stackVertex G) (F.lowerSide G (t, k)) :=
          Foam.mem_sidesAlong.2 hr
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (F.sidesAlong_lowerSide G hplane ▸ hmem)
        exact absurd (hu _ hr ((mem u).2 (by rwa [← wlow]))) hne
    · rintro ⟨e, he, rfl⟩
      refine ⟨(mem _).2 (Finset.mem_filter.1 he).2, fun r hr hrA => ?_⟩
      obtain ⟨hm, -⟩ := F.sidesAlong_middle G F.topSide_spec G.bottomSide_spec
        F.exists_topSide.choose_spec.2.1 (exists_bottomSide G).choose_spec.2.1 e
      have hmem : r ∈ sidesAlong (F.stackVertex G) (side e) :=
        Foam.mem_sidesAlong.2 hr
      refine ((Finset.mem_insert.1 (hm ▸ hmem)).resolve_right fun hru => ?_)
      replace hru := Finset.mem_singleton.1 hru
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 hrA
      have hv : t.val = F.numTriangles + (G.bottomSide e).1.val :=
        congrArg Fin.val (ht.trans (congrArg Prod.fst hru))
      omega
  have dir : ∀ e, Foam.dirTail (F.stack G).toFoam w (side e) =
      lowerHalf ((if 0 < f (F.topPigments a e) then Γ.tail e else Γ.head e), 1) ∧
      Foam.dirHead (F.stack G).toFoam w (side e) =
      lowerHalf ((if 0 < f (F.topPigments a e) then Γ.head e else Γ.tail e), 1) := by
    intro e
    obtain ⟨t₀, t₁, -⟩ := F.topSide_spec e
    have hv : w (side e).1 = f (F.topPigments a e) := wlow _
    unfold Foam.dirTail Foam.dirHead
    simp only [hv]
    constructor <;> split_ifs <;>
      first
        | exact (F.tail_lowerSide G _).trans (congrArg lowerHalf t₀)
        | exact (F.head_lowerSide G _).trans (congrArg lowerHalf t₁)
  have hS' : ∀ e, e ∈ S → f (F.topPigments a e) ≠ 0 := fun e he => (Finset.mem_filter.1 he).2
  have key := eulerChar_emod_two_part hF hw (A₁.map castL)
    (fun t ht => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 ht
      show w (F.lowerSide G (u, 0)).1 ≠ 0
      rw [wlow]; exact (Finset.mem_filter.1 hu).2)
    (fun s s' hs hs' e => by
      obtain ⟨x, hx, rfl⟩ := (bd s).1 hs
      obtain ⟨y, hy, rfl⟩ := (bd s').1 hs'
      rw [(dir x).1, (dir y).1] at e
      rw [hout (hS' x hx) (hS' y hy) (congrArg Prod.fst (lowerHalf_injective e))])
    (fun s s' hs hs' e => by
      obtain ⟨x, hx, rfl⟩ := (bd s).1 hs
      obtain ⟨y, hy, rfl⟩ := (bd s').1 hs'
      rw [(dir x).2, (dir y).2] at e
      rw [hin (hS' x hx) (hS' y hy) (congrArg Prod.fst (lowerHalf_injective e))])
  have hedge : ∀ e (v : (ℝ × ℝ) × ℝ), v ∈ edge (F.stackVertex G) (side e) ↔
      ∃ p, (Γ.tail e = p ∨ Γ.head e = p) ∧ v = lowerHalf (p, 1) := by
    intro e v
    obtain ⟨t₀, t₁, -⟩ := F.topSide_spec e
    simp only [side, edge, tail_lowerSide, head_lowerSide, t₀, t₁, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
    · rintro ⟨p, rfl | rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr rfl]
  let φ : ↥S ≃ {s // IsPartBoundary (F.stack G).toFoam (A₁.map castL) s} :=
    Equiv.ofBijective (fun e => ⟨side e.1, (bd _).2 ⟨e.1, e.2, rfl⟩⟩)
      ⟨fun x y h => Subtype.ext (Γ.eq_of_ends (by
        have h' : F.topSide x.1 = F.topSide y.1 := by
          have := congrArg Subtype.val h
          exact Prod.ext (Fin.castAdd_injective _ _ (congrArg Prod.fst this))
            (congrArg Prod.snd this :)
        have h1 := (F.topSide_spec x.1).1
        have h2 := (F.topSide_spec x.1).2.1
        rw [h', (F.topSide_spec y.1).1] at h1
        rw [h', (F.topSide_spec y.1).2.1] at h2
        rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1])),
      fun s => by
        obtain ⟨e, he, hes⟩ := (bd s.1).1 s.2
        exact ⟨⟨e, he⟩, Subtype.ext hes⟩⟩
  have hcard : Γ.circlesOf S = Nat.card (Quot fun s s' :
      {s // IsPartBoundary (F.stack G).toFoam (A₁.map castL) s} =>
        ∃ v, v ∈ edge (F.stackVertex G) s.1 ∧ v ∈ edge (F.stackVertex G) s'.1) := by
    refine Nat.card_congr (Quot.congr φ fun x y => ?_)
    show _ ↔ ∃ v, v ∈ edge (F.stackVertex G) (side x.1) ∧ v ∈ edge (F.stackVertex G) (side y.1)
    simp only [hedge]
    constructor
    · rintro ⟨p, hx, hy⟩
      exact ⟨_, ⟨p, hx, rfl⟩, p, hy, rfl⟩
    · rintro ⟨_, ⟨p, hx, rfl⟩, q, hy, hq⟩
      exact ⟨p, hx, (Prod.mk.inj (lowerHalf_injective hq)).1.symm ▸ hy⟩
  have himg : ∀ {β : Type} [DecidableEq β]
      (g : Fin (F.numTriangles + G.numTriangles) × Fin 3 → β),
      ((A₁.map castL) ×ˢ (Finset.univ : Finset (Fin 3))).image g =
        (A₁ ×ˢ Finset.univ).image (fun u => g (F.lowerSide G u)) := by
    intro β _ g
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_map]
    constructor
    · rintro ⟨⟨t, k⟩, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨(u, k), hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨u.1, hu, rfl⟩, rfl⟩
  have heuler : eulerChar (F.stackVertex G) (A₁.map castL) = eulerChar F.vertex A₁ := by
    unfold eulerChar
    rw [himg, himg, Finset.card_map]
    simp only [tail_lowerSide, edge_lowerSide]
    rw [← Function.comp_def lowerHalf, ← Function.comp_def (Sym2.map lowerHalf),
      ← Finset.image_image, ← Finset.image_image,
      Finset.card_image_of_injective _ lowerHalf_injective,
      Finset.card_image_of_injective _ (Sym2.map.injective lowerHalf_injective)]
  have key' : eulerChar F.vertex A₁ % 2 = (Γ.circlesOf S : ℤ) % 2 := by
    rw [hcard, ← heuler]
    exact key
  rw [Int.even_iff]
  omega

/-- The monochrome surface below a web has the parity of its circles in the web. -/
theorem even_eulerChar_monochrome_add_circlesOf {γ : Fin Γ.numEdges → Finset (Fin N)}
    (x : Colouring N F.toFoam) (hx : F.topPigments x = γ) (hγ : IsFillable γ) (i : Fin N) :
    Even (eulerChar F.vertex (x.monochrome i) +
      Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e)) := by
  obtain ⟨F₀, G₀, c₀, h₀⟩ := id hγ
  have e : F.topPigments x = G₀.bottomPigments (F₀.upperColouring G₀ c₀) :=
    hx.trans (h₀.symm.trans (F₀.topPigments_lowerColouring G₀ c₀))
  obtain ⟨hx', -⟩ := restrict_glueColouring F G₀ x _ e
  have hc := hγ.isColouring
  have hpos : ∀ s : Finset (Fin N), (0 < if i ∈ s then (1 : ℤ) else 0) ↔ i ∈ s := fun s => by
    split_ifs <;> simp_all
  have hne : ∀ s : Finset (Fin N), (if i ∈ s then (1 : ℤ) else 0) ≠ 0 ↔ i ∈ s := fun s => by
    split_ifs <;> simp_all
  have key := F.even_eulerChar_lower G₀ (F.glueColouring G₀ x _ e)
    (fun s => if i ∈ s then 1 else 0) ((F.glueColouring G₀ x _ e).isUnitCycle_indicator i) ?_ ?_
  · simp only [hne, hx', hx] at key
    exact key
  all_goals
    simp only [hx', hx, hpos, hne]
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    simp only [if_pos ha, if_pos hb] at hab
    by_contra hne'
  · exact Finset.disjoint_left.1 (hc.2.2.1 a b hne' hab) ha hb
  · exact Finset.disjoint_left.1 (hc.2.1 a b hne' hab) ha hb

/-- The bichrome surface below a web has the parity of its circles in the web. -/
theorem even_eulerChar_bichrome_add_circlesOf {γ : Fin Γ.numEdges → Finset (Fin N)}
    (x : Colouring N F.toFoam) (hx : F.topPigments x = γ) (hγ : IsFillable γ) (i j : Fin N) :
    Even (eulerChar F.vertex (x.bichrome i j) +
      Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e))) := by
  obtain ⟨F₀, G₀, c₀, h₀⟩ := id hγ
  have e : F.topPigments x = G₀.bottomPigments (F₀.upperColouring G₀ c₀) :=
    hx.trans (h₀.symm.trans (F₀.topPigments_lowerColouring G₀ c₀))
  obtain ⟨hx', -⟩ := restrict_glueColouring F G₀ x _ e
  have hc := hγ.isColouring
  let f : Finset (Fin N) → ℤ := fun s => (if i ∈ s then 1 else 0) - if j ∈ s then 1 else 0
  have hne : ∀ s, f s ≠ 0 ↔ ¬ (i ∈ s ↔ j ∈ s) := fun s => by
    simp only [f]; split_ifs <;> simp_all
  have hpos : ∀ s, 0 < f s ↔ i ∈ s ∧ j ∉ s := fun s => by
    simp only [f]; split_ifs <;> simp_all
  have key := F.even_eulerChar_lower G₀ (F.glueColouring G₀ x _ e) f
    ((F.glueColouring G₀ x _ e).isUnitCycle_sub i j) ?_ ?_
  · simp only [hne, hx', hx] at key
    exact key
  all_goals
    simp only [hx', hx, hpos, hne]
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    by_contra hne'
    simp only at hab
    split_ifs at hab with h₁ h₂ h₂
  · exact Finset.disjoint_left.1 (hc.2.2.1 a b hne' hab) h₁.1 h₂.1
  · exact hc.tail_ne_head_of_bichrome h₁.1 h₁.2 (by tauto) (by tauto) hab
  · exact hc.tail_ne_head_of_bichrome h₂.1 h₂.2 (by tauto) (by tauto) hab.symm
  · exact Finset.disjoint_left.1 (hc.2.1 a b hne' hab) (show j ∈ γ a by tauto)
      (show j ∈ γ b by tauto)
  · exact Finset.disjoint_left.1 (hc.2.1 a b hne' hab) h₁.1 h₂.1
  · exact hc.tail_ne_head_of_bichrome (i := j) (j := i) (by tauto) (by tauto) h₁.1 h₁.2 hab.symm
  · exact hc.tail_ne_head_of_bichrome (i := j) (j := i) (by tauto) (by tauto) h₂.1 h₂.2 hab
  · exact Finset.disjoint_left.1 (hc.2.2.1 a b hne' hab) (show j ∈ γ a by tauto)
      (show j ∈ γ b by tauto)

end FoamBetween

end GlFoam

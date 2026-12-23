/-
Slab foams whose circles are carried into one another by moves that can be undone.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamCompare

/-!
# Circles under moves with inverses

Two slab foams between the same webs have one colour matrix if their colourings correspond with
the same ends, numerators and Euler characteristics and moves that fix the two planes carry the
circles of each into those of the other and back, positive ones to positive ones.  Unlike in
`GlFoam.SlabFoam.colourMatrix_eq_of_maps`, circles may stay inside the slab.

## Main definitions

* `FloerLinks.Interchange.IsCircleExchange`: the moves.

## Main results

* `FloerLinks.Interchange.positiveCircleCount_eq_of_inverse`: circles of closed foams.
* `FloerLinks.Interchange.colourMatrix_eq_of_exchange`: **the comparison**.
-/

open GlFoam GlFoam.Triangulation GlFoam.SlabFoam

namespace FloerLinks.Interchange

variable {N : ℕ} {i j : Fin N}

section Closed

variable {α : Type} [DecidableEq α] {F F' : Foam α}

/-- A map that carries circle sides to circles carries circles to circles. -/
theorem reachable_map (c : Colouring N F) (c' : Colouring N F') {f : α → α}
    (hs : ∀ s, c.IsCircleSide i j s →
      (c'.circleGraph i j).Reachable (f (tail F.vertex s)) (f (head F.vertex s)))
    {v w : α} (hr : (c.circleGraph i j).Reachable v w) :
    (c'.circleGraph i j).Reachable (f v) (f w) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail v w _ hadj ih =>
    obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
    refine ih.trans ?_
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2 ▸ hs u hu
    · exact h1 ▸ h2 ▸ (hs u hu).symm

/-- If maps carry circle sides to circles, take the points of a positive circle back to it and
positive circles to positive ones, the positive circles are equal in number. -/
theorem positiveCircleCount_eq_of_inverse (c : Colouring N F) (c' : Colouring N F')
    (hF : F.IsClosed) (hF' : F'.IsClosed) (f g : α → α)
    (hfs : ∀ s, c.IsCircleSide i j s →
      (c'.circleGraph i j).Reachable (f (tail F.vertex s)) (f (head F.vertex s)))
    (hgs : ∀ s, c'.IsCircleSide i j s →
      (c.circleGraph i j).Reachable (g (tail F'.vertex s)) (g (head F'.vertex s)))
    (hgf : ∀ v, c.PositiveAt i j v → (c.circleGraph i j).Reachable (g (f v)) v)
    (hfg : ∀ v, c'.PositiveAt i j v → (c'.circleGraph i j).Reachable (f (g v)) v)
    (hp : ∀ v, c.PositiveAt i j v → c'.PositiveAt i j (f v))
    (hp' : ∀ v, c'.PositiveAt i j v → c.PositiveAt i j (g v)) :
    c.positiveCircleCount i j = c'.positiveCircleCount i j := by
  rw [c.positiveCircleCount_eq_ncard hF (A := Set.univ)
      fun s _ => ⟨_, trivial, SimpleGraph.Reachable.refl _⟩,
    c'.positiveCircleCount_eq_ncard hF' (A := Set.univ)
      fun s _ => ⟨_, trivial, SimpleGraph.Reachable.refl _⟩]
  refine Set.ncard_congr
    (fun C _ => C.lift (fun v => (c'.circleGraph i j).connectedComponentMk (f v)) fun v w p _ =>
      SimpleGraph.ConnectedComponent.sound (reachable_map c c' hfs ⟨p⟩)) ?_ ?_ ?_
  · rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact ⟨f v, ⟨trivial, hp v hv⟩, rfl⟩
  · rintro _ _ ⟨v, ⟨-, hv⟩, rfl⟩ ⟨w, ⟨-, hw⟩, rfl⟩ e
    exact SimpleGraph.ConnectedComponent.sound (((hgf v hv).symm.trans
      (reachable_map c' c hgs (SimpleGraph.ConnectedComponent.exact e))).trans (hgf w hw))
  · rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact ⟨_, ⟨g v, ⟨trivial, hp' v hv⟩, rfl⟩, SimpleGraph.ConnectedComponent.sound (hfg v hv)⟩

end Closed

variable {Γ Γ' : PlaneWeb} {S S' : SlabFoam Γ Γ'}

/-- Moves of the slab that fix the planes, carry the circles of two pigments of each coloured slab
foam into those of the other and back, and positive ones to positive ones. -/
structure IsCircleExchange (c : Colouring N S.toFoam) (c' : Colouring N S'.toFoam) (i j : Fin N)
    (f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) : Prop where
  /-- The first move fixes the planes. -/
  fixes : ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → f v = v
  /-- The second move fixes the planes. -/
  fixes' : ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → g v = v
  /-- The first move carries circle sides to circles. -/
  carry : ∀ u, c.IsCircleSide i j u →
    (c'.circleGraph i j).Reachable (f (tail S.vertex u)) (f (head S.vertex u))
  /-- The second move carries circle sides to circles. -/
  carry' : ∀ u, c'.IsCircleSide i j u →
    (c.circleGraph i j).Reachable (g (tail S'.vertex u)) (g (head S'.vertex u))
  /-- The second move undoes the first along positive circles. -/
  back : ∀ v, c.PositiveAt i j v → (c.circleGraph i j).Reachable (g (f v)) v
  /-- The first move undoes the second along positive circles. -/
  back' : ∀ v, c'.PositiveAt i j v → (c'.circleGraph i j).Reachable (f (g v)) v
  /-- The first move keeps positive circles positive. -/
  positive : ∀ v, c.PositiveAt i j v → c'.PositiveAt i j (f v)
  /-- The second move keeps positive circles positive. -/
  positive' : ∀ v, c'.PositiveAt i j v → c.PositiveAt i j (g v)

/-- The exchange the other way round. -/
theorem IsCircleExchange.symm {c : Colouring N S.toFoam} {c' : Colouring N S'.toFoam}
    {f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (H : IsCircleExchange c c' i j f g) :
    IsCircleExchange c' c i j g f :=
  ⟨H.fixes', H.fixes, H.carry', H.carry, H.back', H.back, H.positive', H.positive⟩

section Fillings

variable (F : SlabFoam PlaneWeb.empty Γ) (G : SlabFoam Γ' PlaneWeb.empty)

/-- The middle storey of a filled slab foam. -/
noncomputable abbrev middleColouring (d : Colouring N ((F.stack S).stack G).toFoam) :
    Colouring N S.toFoam :=
  F.upperColouring S ((F.stack S).lowerColouring G d)

/-- Circles of the middle storey are circles of the filled foam. -/
theorem reachable_middleStorey (d : Colouring N ((F.stack S).stack G).toFoam)
    {v w : (ℝ × ℝ) × ℝ} (hr : ((middleColouring F G d).circleGraph i j).Reachable v w) :
    (d.circleGraph i j).Reachable (middleStorey v) (middleStorey w) := by
  obtain ⟨-, mid, -⟩ := exists_circleSide_stack_stack F S G d i j
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail v w _ hadj ih =>
    obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
    obtain ⟨s, hs, hse⟩ := mid u hu
    rw [he, Sym2.map_mk] at hse
    refine ih.trans ?_
    have hadj := (d.circleGraph_adj hs).reachable
    rcases Sym2.eq_iff.1 hse with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact e₁ ▸ e₂ ▸ hadj
    · exact e₁ ▸ e₂ ▸ hadj.symm

/-- The carried moves send circle sides to circles, take positive points back and keep them
positive. -/
theorem middleMove_exchange (d : Colouring N ((F.stack S).stack G).toFoam)
    (d' : Colouring N ((F.stack S').stack G).toFoam) {f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hlow : F.lowerColouring S ((F.stack S).lowerColouring G d) =
      F.lowerColouring S' ((F.stack S').lowerColouring G d'))
    (hupp : (F.stack S).upperColouring G d = (F.stack S').upperColouring G d')
    (H : IsCircleExchange (middleColouring F G d) (middleColouring F G d') i j f g) :
    (∀ s, d.IsCircleSide i j s → (d'.circleGraph i j).Reachable
        (middleMove f (tail ((F.stack S).stack G).vertex s))
        (middleMove f (head ((F.stack S).stack G).vertex s))) ∧
      (∀ v, d.PositiveAt i j v →
        (d.circleGraph i j).Reachable (middleMove g (middleMove f v)) v) ∧
      ∀ v, d.PositiveAt i j v → d'.PositiveAt i j (middleMove f v) := by
  obtain ⟨lo, hi⟩ := height_outer_stack_stack F G
  obtain ⟨qlow, qmid, qupp⟩ := exists_circleSide_stack_stack F S' G d' i j
  have outer : ∀ {s : ((F.stack S).stack G).Side} {t : ((F.stack S').stack G).Side} {e},
      d'.IsCircleSide i j t → edge ((F.stack S').stack G).vertex t = e →
      e = edge ((F.stack S).stack G).vertex s →
      (∀ v ∈ e, v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2) →
      (d'.circleGraph i j).Reachable (middleMove f (tail ((F.stack S).stack G).vertex s))
        (middleMove f (head ((F.stack S).stack G).vertex s)) := by
    intro s t e ht he hes hout
    subst hes
    have e₁ : ∀ v ∈ edge ((F.stack S).stack G).vertex s, middleMove f v = v := fun v hv =>
      if_pos (hout v hv)
    rw [e₁ _ (Sym2.mem_mk_left _ _), e₁ _ (Sym2.mem_mk_right _ _)]
    have hadj := (d'.circleGraph_adj ht).reachable
    rcases Sym2.eq_iff.1 he with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
    · exact k₁ ▸ k₂ ▸ hadj
    · exact k₁ ▸ k₂ ▸ hadj.symm
  -- a point with a positive side lies outside the middle or is one of the middle storey
  have cases' : ∀ v, d.PositiveAt i j v →
      ((v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2) ∧ d'.PositiveAt i j v) ∨
        ∃ w, (middleColouring F G d).PositiveAt i j w ∧ middleStorey w = v := by
    rintro v ⟨s, hs, hp, hsv⟩
    have hm : v ∈ edge ((F.stack S).stack G).vertex s :=
      Sym2.mem_iff.2 (hsv.imp Eq.symm Eq.symm)
    rcases (F.stack S).stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨a, b⟩ := circleSide_lowerSide (F.stack S) G d i j u
      rw [a] at hs
      rw [b] at hp
      rcases F.stackSide_cases S u with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · obtain ⟨a', b'⟩ := circleSide_lowerSide F S ((F.stack S).lowerColouring G d) i j u
        obtain ⟨t, ht, hte, htp⟩ := qlow u (hlow ▸ a'.1 hs)
        have he : edge ((F.stack S').stack G).vertex t =
            edge ((F.stack S).stack G).vertex ((F.stack S).lowerSide G (F.lowerSide S u)) := by
          rw [hte]
          refine ((Sym2.map_map (g := lowerHalf) (f := lowerHalf) _).symm.trans ?_)
          exact ((congrArg (Sym2.map lowerHalf) (edge_lowerSide F S u)).symm.trans
            (edge_lowerSide (F.stack S) G (F.lowerSide S u)).symm)
        rw [← he] at hm
        exact Or.inl ⟨lo u v (hte ▸ hm), t, ht, htp.2 (hlow ▸ b'.1 hp),
          (Sym2.mem_iff.1 hm).imp Eq.symm Eq.symm⟩
      · obtain ⟨a', b'⟩ := circleSide_upperSide F S ((F.stack S).lowerColouring G d) i j u
        have he : edge ((F.stack S).stack G).vertex ((F.stack S).lowerSide G (F.upperSide S u)) =
            (edge S.vertex u).map middleStorey := by
          rw [← lowerHalf_comp_upperHalf, ← Sym2.map_map]
          exact (edge_lowerSide (F.stack S) G (F.upperSide S u)).trans
            (congrArg (Sym2.map lowerHalf) (edge_upperSide F S u))
        rw [he, Sym2.mem_map] at hm
        obtain ⟨w, hw, hwv⟩ := hm
        exact Or.inr ⟨w, ⟨u, a'.1 hs, b'.1 hp, (Sym2.mem_iff.1 hw).imp Eq.symm Eq.symm⟩, hwv⟩
    · obtain ⟨a, b⟩ := circleSide_upperSide (F.stack S) G d i j u
      obtain ⟨t, ht, hte, htp⟩ := qupp u (hupp ▸ a.1 hs)
      have he : edge ((F.stack S').stack G).vertex t =
          edge ((F.stack S).stack G).vertex ((F.stack S).upperSide G u) := by
        rw [hte, show edge ((F.stack S).stack G).vertex _ = _ from edge_upperSide _ G u]
      rw [← he] at hm
      exact Or.inl ⟨hi u v (hte ▸ hm), t, ht, htp.2 (hupp ▸ b.1 hp),
        (Sym2.mem_iff.1 hm).imp Eq.symm Eq.symm⟩
  refine ⟨fun s hs => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rcases circleSide_stack_stack_cases F S G d i j hs with
      ⟨u, hu, he, -⟩ | ⟨u, hu, he⟩ | ⟨u, hu, he, -⟩
    · obtain ⟨t, ht, hte, -⟩ := qlow u (hlow ▸ hu)
      exact outer ht hte he (lo u)
    · have k := reachable_middleStorey F G d' (H.carry u hu)
      rw [← middleMove_middleStorey H.fixes, ← middleMove_middleStorey H.fixes] at k
      rw [edge, Sym2.map_mk] at he
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [← e₁, ← e₂]; exact k
      · rw [← e₁, ← e₂]; exact k.symm
    · obtain ⟨t, ht, hte, -⟩ := qupp u (hupp ▸ hu)
      exact outer ht hte he (hi u)
  · rcases cases' v hv with ⟨hout, -⟩ | ⟨w, hw, rfl⟩
    · rw [show middleMove f v = v from if_pos hout, show middleMove g v = v from if_pos hout]
    · rw [middleMove_middleStorey H.fixes, middleMove_middleStorey H.fixes']
      exact reachable_middleStorey F G d (H.back w hw)
  · rcases cases' v hv with ⟨hout, hpos⟩ | ⟨w, hw, rfl⟩
    · rwa [show middleMove f v = v from if_pos hout]
    · obtain ⟨u, hu, hp, hw'⟩ := H.positive w hw
      rw [middleMove_middleStorey H.fixes]
      obtain ⟨a, b⟩ := circleSide_upperSide F S' ((F.stack S').lowerColouring G d') i j u
      obtain ⟨a', b'⟩ := circleSide_lowerSide (F.stack S') G d' i j (F.upperSide S' u)
      refine ⟨_, a'.2 (a.2 hu), b'.2 (b.2 hp), ?_⟩
      rcases hw' with e | e
      · exact Or.inl (((F.stack S').tail_lowerSide G _).trans
          ((congrArg lowerHalf ((F.tail_upperSide S' u).trans (congrArg upperHalf e))).trans
            (congrFun lowerHalf_comp_upperHalf _)))
      · exact Or.inr (((F.stack S').head_lowerSide G _).trans
          ((congrArg lowerHalf ((F.head_upperSide S' u).trans (congrArg upperHalf e))).trans
            (congrFun lowerHalf_comp_upperHalf _)))

/-- Filled slab foams have as many positive circles. -/
theorem positiveCircleCount_eq_of_exchange (d : Colouring N ((F.stack S).stack G).toFoam)
    (d' : Colouring N ((F.stack S').stack G).toFoam) {f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hlow : F.lowerColouring S ((F.stack S).lowerColouring G d) =
      F.lowerColouring S' ((F.stack S').lowerColouring G d'))
    (hupp : (F.stack S).upperColouring G d = (F.stack S').upperColouring G d')
    (H : IsCircleExchange (middleColouring F G d) (middleColouring F G d') i j f g) :
    d.positiveCircleCount i j = d'.positiveCircleCount i j := by
  obtain ⟨hfs, hgf, hp⟩ := middleMove_exchange F G d d' hlow hupp H
  obtain ⟨hgs, hfg, hp'⟩ := middleMove_exchange F G d' d hlow.symm hupp.symm H.symm
  exact positiveCircleCount_eq_of_inverse d d' (isClosed_of_empty _) (isClosed_of_empty _) _ _
    hfs hgs hgf hfg hp hp'

end Fillings

open Classical in
/-- **Comparison.**  Slab foams whose colourings correspond with the same ends, numerators and
Euler characteristics, and whose circles moves exchange, have the same colour matrix. -/
theorem colourMatrix_eq_of_exchange (σ : Colouring N S.toFoam ≃ Colouring N S'.toFoam)
    (hb : ∀ c, S'.bottomPigments (σ c) = S.bottomPigments c)
    (ht : ∀ c, S'.topPigments (σ c) = S.topPigments c)
    (hnum : ∀ c, S'.numerator (σ c) = S.numerator c)
    (hmono : ∀ c i, eulerChar S'.vertex ((σ c).monochrome i) =
      eulerChar S.vertex (c.monochrome i))
    (hbi : ∀ c i j, eulerChar S'.vertex ((σ c).bichrome i j) =
      eulerChar S.vertex (c.bichrome i j))
    (hx : ∀ c, FoamBetween.IsFillable (S.bottomPigments c) →
      FoamBetween.IsFillable (S.topPigments c) → ∀ i j, ∃ f g,
        IsCircleExchange c (σ c) i j f g) :
    colourMatrix N S = colourMatrix N S' := by
  funext γ γ'
  unfold colourMatrix
  refine Finset.sum_equiv σ (fun c => by simp [hb c, ht c]) fun c _ => ?_
  rw [hnum c]
  congr 1
  by_cases hfill : FoamBetween.IsFillable (S.bottomPigments c) ∧
      FoamBetween.IsFillable (S.topPigments c)
  swap
  · rw [transferWeight, dif_neg hfill, transferWeight, dif_neg (by rwa [hb c, ht c])]
  obtain ⟨F, G₀, c₀, e₁⟩ := id hfill.1
  obtain ⟨F₁, G, c₁, e₂⟩ := id hfill.2
  set x := F.lowerColouring G₀ c₀
  set z := F₁.upperColouring G c₁
  have e₂' : S.topPigments c = G.bottomPigments z :=
    e₂.symm.trans (F₁.topPigments_lowerColouring G c₁)
  have glue : ∀ {T : SlabFoam Γ Γ'} (y : Colouring N T.toFoam),
      F.topPigments x = T.bottomPigments y → T.topPigments y = G.bottomPigments z →
      ∃ d : Colouring N ((F.toSlab.stack T).stack G.toSlab).toFoam,
        F.toSlab.lowerColouring T ((F.toSlab.stack T).lowerColouring G.toSlab d) = x ∧
        F.toSlab.upperColouring T ((F.toSlab.stack T).lowerColouring G.toSlab d) = y ∧
        (F.toSlab.stack T).upperColouring G.toSlab d = z := by
    intro T y ey ey'
    obtain ⟨hl, hr⟩ := restrict_glueColouring F.toSlab T x y ey
    obtain ⟨hl', hr'⟩ := restrict_glueColouring (F.toSlab.stack T) G.toSlab
      (F.toSlab.glueColouring T x y ey) z (by rw [topPigments_stack, hr]; exact ey')
    exact ⟨_, (congrArg (F.toSlab.lowerColouring T) hl').trans hl,
      (congrArg (F.toSlab.upperColouring T) hl').trans hr, hr'⟩
  obtain ⟨d, dx, dy, dz⟩ := glue c e₁ e₂'
  obtain ⟨d', dx', dy', dz'⟩ := glue (σ c) (e₁.trans (hb c).symm) ((ht c).trans e₂')
  subst dy
  have hcirc : ∀ i j, d.positiveCircleCount i j = d'.positiveCircleCount i j := fun i j => by
    obtain ⟨f, g, H⟩ := hx _ hfill.1 hfill.2 i j
    exact positiveCircleCount_eq_of_exchange _ _ d d' (dx.trans dx'.symm) (dz.trans dz'.symm)
      (dy'.symm ▸ H)
  have hw : d.colourWeight = d'.colourWeight := by
    refine d.colourWeight_congr d' (fun i => ?_) (fun i k => ?_) hcirc
    · rw [eulerChar_monochrome_stack, eulerChar_monochrome_stack, eulerChar_monochrome_stack,
        eulerChar_monochrome_stack, topPigments_stack, topPigments_stack, dx, dz, dx', dy', dz',
        hmono _ i, ht]
    · rw [eulerChar_bichrome_stack, eulerChar_bichrome_stack, eulerChar_bichrome_stack,
        eulerChar_bichrome_stack, topPigments_stack, topPigments_stack, dx, dz, dx', dy', dz',
        hbi _ i k, ht]
  have k := colourWeight_stack_stack F S G d hfill.1 hfill.2
  have k' := colourWeight_stack_stack F S' G d' (by rw [dy', hb]; exact hfill.1)
    (by rw [dy', ht]; exact hfill.2)
  rw [dx, dz] at k
  rw [dx', dy', dz'] at k'
  rw [k, k'] at hw
  exact mul_left_cancel₀ ((FoamBetween.lowerWeight_ne_zero_iff F x).2 (e₁.symm ▸ hfill.1))
    (mul_right_cancel₀ ((FoamBetween.upperWeight_ne_zero_iff G z).2 (e₂' ▸ hfill.2)) hw)

end FloerLinks.Interchange

/-
Locality of the entries, wherever the vertices of the webs are.
-/
import Canon.Lemmas.FloerLinks.Locality.Ratio

/-!
# One factor between any two contexts

The webs may have vertices in the disc and off it.  The arcs over the disc are the same in both
contexts, those off it depend on the context alone, and the parity of the circles that they form
together is that of the two parts, each closed up by arcs between the open ends over the disc.

* `GlFoam.IsArcSystem.even_count_parts`: the parity of two parts.
* `FloerLinks.Locality.outerCircleCount_eq`: the arcs off the disc are upright paths.
* `FloerLinks.Locality.IsContext.exists_ratio`: **one factor between any two contexts.**
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine Set

noncomputable section

/-- **Two parts of a system.**  Each part is closed up by arcs between the open ends of the first,
in the two directions. -/
theorem GlFoam.IsArcSystem.even_count_parts {X E₁ E₂ ι : Type*} [Finite E₁] [Finite E₂] [Finite ι]
    {s₁ t₁ : E₁ → X} {s₂ t₂ : E₂ → X} {u d : ι → X}
    (h : IsArcSystem (Sum.elim s₁ s₂) (Sum.elim t₁ t₂)) (hu : Function.Injective u)
    (hd : Function.Injective d) (ru : range u = range t₁ \ range s₁)
    (rd : range d = range s₁ \ range t₁) :
    IsArcSystem (Sum.elim s₂ d) (Sum.elim t₂ u) ∧
      Even (arcCircleCount (Sum.elim s₁ u) (Sum.elim t₁ d) +
        arcCircleCount (Sum.elim s₂ d) (Sum.elim t₂ u) +
        arcCircleCount (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) + Nat.card ι) := by
  have mu : ∀ r, u r ∈ range t₁ \ range s₁ := fun r => ru ▸ mem_range_self r
  have md : ∀ r, d r ∈ range s₁ \ range t₁ := fun r => rd ▸ mem_range_self r
  have start : ∀ a b, s₁ a ≠ s₂ b := fun a b e =>
    Sum.inl_ne_inr (h.start_injective (a₁ := .inl a) (a₂ := .inr b) e)
  have stop : ∀ a b, t₁ a ≠ t₂ b := fun a b e =>
    Sum.inl_ne_inr (h.end_injective (a₁ := .inl a) (a₂ := .inr b) e)
  have h₂ : IsArcSystem (Sum.elim s₂ d) (Sum.elim t₂ u) := by
    refine ⟨(h.start_injective.comp Sum.inr_injective).sumElim hd fun b r e => ?_,
      (h.end_injective.comp Sum.inr_injective).sumElim hu fun b r e => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (md r).1
      exact start a b (ha.trans e.symm)
    · obtain ⟨a, ha⟩ := (mu r).1
      exact stop a b (ha.trans e.symm)
    rintro (b | r)
    · obtain ⟨a | b', hc⟩ := h.exists_next (.inr b)
      · obtain ⟨r, hr⟩ : s₁ a ∈ range d :=
          rd ▸ ⟨mem_range_self a, fun ⟨a', ha'⟩ => stop a' b (ha'.trans hc)⟩
        exact ⟨.inr r, hr.trans hc⟩
      · exact ⟨.inl b', hc⟩
    · obtain ⟨a, ha⟩ := (mu r).1
      obtain ⟨a' | b, hc⟩ := h.exists_next (.inl a)
      · exact absurd ⟨a', hc.trans ha⟩ (mu r).2
      · exact ⟨.inl b, hc.trans ha⟩
  refine ⟨h₂, IsArcSystem.even_count_glue
    ⟨(h.start_injective.comp Sum.inl_injective).sumElim hu fun a r e => (mu r).2 ⟨a, e⟩,
      (h.end_injective.comp Sum.inl_injective).sumElim hd fun a r e => (md r).2 ⟨a, e⟩, ?_⟩
    h₂ h fun r r' e => (mu r).2 (e ▸ (md r').1)⟩
  rintro (a | r)
  · by_cases ha : t₁ a ∈ range s₁
    · exact ⟨.inl ha.choose, ha.choose_spec⟩
    · obtain ⟨r, hr⟩ : t₁ a ∈ range u := ru ▸ ⟨mem_range_self a, ha⟩
      exact ⟨.inr r, hr⟩
  · obtain ⟨a, ha⟩ := (md r).1
    exact ⟨.inl a, ha⟩

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}
  {V : FoamBetween Δ Δ'} {i j : Fin N}

/-- **The arcs off the disc are upright paths** between the levels, whatever closes them up. -/
theorem outerCircleCount_eq (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (ho : y.IsOpenArcs i j) {F : Type*} [Finite F]
    {sR tR : F → (ℝ × ℝ) × ℝ}
    (fine : IsArcSystem (Sum.elim (fun x : OuterArcs U y i j => head W.vertex x.1.1) sR)
      (Sum.elim (fun x : OuterArcs U y i j => tail W.vertex x.1.1) tR)) {A B : Set (ℝ × ℝ)}
    (hA : A = y.startsAt i j 0 \ U) (hB : B = y.startsAt i j 1 \ U) :
    arcCircleCount (Sum.elim (fun x : OuterArcs U y i j => head W.vertex x.1.1) sR)
        (Sum.elim (fun x : OuterArcs U y i j => tail W.vertex x.1.1) tR) =
      arcCircleCount
        (Sum.elim (Sum.elim (fun p : A => ((p : ℝ × ℝ), (0 : ℝ))) fun p : B => (p.1, 1)) sR)
        (Sum.elim (Sum.elim (fun p : A => ((p : ℝ × ℝ), (1 : ℝ))) fun p : B => (p.1, 0)) tR) := by
  classical
  let sI : OuterArcs U y i j → (ℝ × ℝ) × ℝ := fun x => head W.vertex x.1.1
  let tI : OuterArcs U y i j → (ℝ × ℝ) × ℝ := fun x => tail W.vertex x.1.1
  let sP : A ⊕ B → (ℝ × ℝ) × ℝ :=
    Sum.elim (fun p => ((p : ℝ × ℝ), 0)) fun p => ((p : ℝ × ℝ), 1)
  let tP : A ⊕ B → (ℝ × ℝ) × ℝ :=
    Sum.elim (fun p => ((p : ℝ × ℝ), 1)) fun p => ((p : ℝ × ℝ), 0)
  change IsArcSystem (Sum.elim sI sR) (Sum.elim tI tR) at fine
  have hsI : Function.Injective sI := fine.start_injective.comp Sum.inl_injective
  have htI : Function.Injective tI := fine.end_injective.comp Sum.inl_injective
  have apart : ∀ {p : ℝ × ℝ} {z : ℝ}, z = 0 ∨ z = 1 → p ∈ y.startsAt i j z →
      p ∈ y.endsAt i j z → False := fun hz h h' =>
    Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j hz) h h'
  have hS : ∀ q, ∃ x, sI x = sP q := by
    rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · obtain ⟨⟨x, hx⟩, hU'⟩ : p ∈ y.startsAt i j 0 \ U := hA ▸ hp
      exact ⟨⟨x, by rw [hx]; exact hU'⟩, hx⟩
    · obtain ⟨⟨x, hx⟩, hU'⟩ : p ∈ y.startsAt i j 1 \ U := hB ▸ hp
      exact ⟨⟨x, by rw [hx]; exact hU'⟩, hx⟩
  have hz : ∀ q, ((sP q).2 = 0 ∨ (sP q).2 = 1) ∧ ((tP q).2 = 0 ∨ (tP q).2 = 1) := by
    rintro (q | q) <;> simp [sP, tP]
  have hst : ∀ q, (sP q).1 ∈ y.startsAt i j (sP q).2 := fun q =>
    let ⟨x, hx⟩ := hS q; ⟨x.1, hx⟩
  -- an arc at whose start no arc ends begins a path
  have begins : ∀ x, (∀ e, tI e ≠ sI x) → ∃ p z₀ z₁, p ∉ U ∧ (z₀ = 0 ∧ z₁ = 1 ∨ z₀ = 1 ∧ z₁ = 0) ∧
      p ∈ y.startsAt i j z₀ ∧ p ∈ y.endsAt i j z₁ ∧ sI x = (p, z₀) ∧
        Relation.EqvGen (ArcStep sI tI) (p, z₀) (p, z₁) := by
    intro x hx
    obtain ⟨p, z₀, z₁, hp, hzz, hs, he, -, hxp, hpp⟩ := exists_path hW hU hΓ y ho x
    exact ⟨p, z₀, z₁, hp, hzz, hs, he, eq_of_eqvGen_of_source hsI htI hxp hx
      fun a h => apart (hzz.imp And.left And.left) hs ⟨a.1, h⟩, hpp⟩
  have hpath : ∀ q, Relation.EqvGen (ArcStep sI tI) (sP q) (tP q) ∧ ∃ x, tI x = tP q := by
    intro q
    obtain ⟨x, hx⟩ := hS q
    obtain ⟨p, z₀, z₁, hp, hzz, -, ⟨b, hb⟩, hxp, hpp⟩ := begins x fun e he =>
      apart (hz q).1 (hst q) ⟨e.1, he.trans hx⟩
    have e : sP q = (p, z₀) := hx.symm.trans hxp
    have hw : tP q = (p, z₁) := by
      rcases q with q | q <;> rcases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [sP, tP] at e ⊢ <;> exact e
    have hbU : (head W.vertex b.1).1 ∉ U := fun h =>
      hp (by simpa [hb] using (head_mem_iff_tail_mem hW hU hΓ y b).1.1 h)
    exact ⟨by rw [e, hw]; exact hpp, ⟨b, hbU⟩, hb.trans hw.symm⟩
  have hP : IsArcSystem (Sum.elim sP sR) (Sum.elim tP tR) := by
    refine ⟨Function.Injective.sumElim ?_ (fine.start_injective.comp Sum.inr_injective) ?_,
      Function.Injective.sumElim ?_ (fine.end_injective.comp Sum.inr_injective) ?_, ?_⟩
    · rintro (a | a) (b | b) e <;> simp [sP] at e
      exacts [congrArg Sum.inl (Subtype.ext e), congrArg Sum.inr (Subtype.ext e)]
    · intro q r e
      obtain ⟨x, hx⟩ := hS q
      exact Sum.inl_ne_inr (fine.start_injective (a₁ := .inl x) (a₂ := .inr r) (hx.trans e))
    · rintro (a | a) (b | b) e <;> simp [tP] at e
      exacts [congrArg Sum.inl (Subtype.ext e), congrArg Sum.inr (Subtype.ext e)]
    · intro q r e
      obtain ⟨-, x, hx⟩ := hpath q
      exact Sum.inl_ne_inr (fine.end_injective (a₁ := .inl x) (a₂ := .inr r) (hx.trans e))
    rintro (q | r)
    · obtain ⟨-, x, hx⟩ := hpath q
      obtain ⟨c | r, hc⟩ := fine.exists_next (.inl x)
      · exact (apart (hz q).2 ⟨c.1, hc.trans hx⟩ ⟨x.1, hx⟩).elim
      · exact ⟨.inr r, hc.trans hx⟩
    · obtain ⟨x | r', hc⟩ := fine.exists_next (.inr r)
      · obtain ⟨p, z₀, z₁, hp, hzz, hs, -, hxp, -⟩ := begins x fun e he =>
          Sum.inl_ne_inr (fine.end_injective (a₁ := .inl e) (a₂ := .inr r) (he.trans hc))
        rcases hzz with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨.inl (.inl ⟨p, hA ▸ ⟨hs, hp⟩⟩), hxp.symm.trans hc⟩
        · exact ⟨.inl (.inr ⟨p, hB ▸ ⟨hs, hp⟩⟩), hxp.symm.trans hc⟩
      · exact ⟨.inr r', hc⟩
  have hfin : ∀ z : ℝ, (y.startsAt i j z).Finite := fun z =>
    (Set.finite_range fun x : y.PositiveSides i j => (head W.vertex x.1).1).subset
      fun p ⟨x, hx⟩ => ⟨x, congrArg Prod.fst hx⟩
  have : Finite A := (show A.Finite from hA ▸ (hfin 0).subset sdiff_subset).to_subtype
  have : Finite B := (show B.Finite from hB ▸ (hfin 1).subset sdiff_subset).to_subtype
  refine arcCircleCount_contract fine hP (fun q => (hpath q).1) (fun q a e => ?_) (fun q a e => ?_)
    (fun q e => ?_) fun a => ?_
  · exact apart (hz q).1 (hst q) ⟨a.1, e⟩
  · obtain ⟨-, x, hx⟩ := hpath q
    exact apart (hz q).2 ⟨a.1, e⟩ ⟨x.1, hx⟩
  · rcases q with q | q <;> norm_num [sP, tP] at e
  obtain ⟨p, z₀, z₁, hp, hzz, hs, -, -, hap, -⟩ := exists_path hW hU hΓ y ho a
  rcases hzz with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨.inl ⟨p, hA ▸ ⟨hs, hp⟩⟩, hap⟩
  · exact ⟨.inr ⟨p, hB ▸ ⟨hs, hp⟩⟩, hap⟩

/-- The open ends over the disc lie in the two levels. -/
theorem innerArc_ends (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (ho : y.IsOpenArcs i j) :
    (range fun x : InnerArcs U y i j => tail W.vertex x.1.1) \
        (range fun x : InnerArcs U y i j => head W.vertex x.1.1) =
      {v | v.1 ∈ U ∧ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 ∈ y.endsAt i j v.2} ∧
    (range fun x : InnerArcs U y i j => head W.vertex x.1.1) \
        (range fun x : InnerArcs U y i j => tail W.vertex x.1.1) =
      {v | v.1 ∈ U ∧ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 ∈ y.startsAt i j v.2} := by
  have mem := head_mem_iff_tail_mem (i := i) (j := j) hW hU hΓ y
  constructor <;> ext v <;> constructor
  · rintro ⟨⟨x, rfl⟩, hv⟩
    have hin := (mem x.1).1.1 x.2
    refine ⟨hin, ?_, x.1, rfl⟩
    by_contra! h
    have hz := W.toSlab.height_mem x.1.1.1 x.1.1.2
    obtain ⟨z, hz⟩ := ho.next x.1 ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2 h.2⟩
    exact hv ⟨⟨z, by rw [hz]; exact hin⟩, hz⟩
  · rintro ⟨hin, hz, x, hx⟩
    refine ⟨⟨⟨x, (mem x).1.2 (by rw [hx]; exact hin)⟩, hx⟩, fun ⟨z, hz'⟩ => ?_⟩
    exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j hz) ⟨z.1, hz'⟩ ⟨x, hx⟩
  · rintro ⟨⟨x, rfl⟩, hv⟩
    refine ⟨x.2, ?_, x.1, rfl⟩
    by_contra! h
    have hz := W.toSlab.height_mem x.1.1.1 (x.1.1.2 + 1)
    obtain ⟨z, hz⟩ := ho.prev x.1 ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2 h.2⟩
    exact hv ⟨⟨z, (mem z).1.2 (by rw [hz]; exact x.2)⟩, hz⟩
  · rintro ⟨hin, hz, x, hx⟩
    refine ⟨⟨⟨x, by rw [hx]; exact hin⟩, hx⟩, fun ⟨z, hz'⟩ => ?_⟩
    exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j hz) ⟨x, hx⟩ ⟨z.1, hz'⟩

/-- The circles of upright paths off the disc, of references in the levels, and of arcs from the
points `d` to the points `u`. -/
def outerPathCount {ι : Type*} (A B : Set (ℝ × ℝ)) (R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (u d : ι → (ℝ × ℝ) × ℝ) : ℕ :=
  arcCircleCount
    (Sum.elim (Sum.elim (fun p : A => ((p : ℝ × ℝ), (0 : ℝ))) fun p : B => (p.1, 1))
      (Sum.elim (Sum.elim (fun r : ↥R₀ => (r.1.2, 0)) fun r : ↥R₁ => (r.1.1, 1)) d))
    (Sum.elim (Sum.elim (fun p : A => ((p : ℝ × ℝ), (1 : ℝ))) fun p : B => (p.1, 0))
      (Sum.elim (Sum.elim (fun r : ↥R₀ => (r.1.1, 0)) fun r : ↥R₁ => (r.1.2, 1)) u))

/-- **The parity of the circles** is that of the arcs over the disc, closed up, and of a number of
the coloured webs. -/
theorem even_openCircleCount (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (hγ : IsFillable (W.bottomPigments y))
    (hγ' : IsFillable (W.topPigments y)) {L₀ L₁ : LevelData N}
    (h₀ : L₀.Fits (W.bottomPigments y)) (h₁ : L₁.Fits (W.topPigments y)) (hij : i < j)
    {ι : Type*} [Finite ι] {u d : ι → (ℝ × ℝ) × ℝ} (hu : Function.Injective u)
    (hd : Function.Injective d)
    (ru : range u = (range fun x : InnerArcs U y i j => tail W.vertex x.1.1) \
      range fun x : InnerArcs U y i j => head W.vertex x.1.1)
    (rd : range d = (range fun x : InnerArcs U y i j => head W.vertex x.1.1) \
      range fun x : InnerArcs U y i j => tail W.vertex x.1.1) :
    Even (arcCircleCount (Sum.elim (fun x : InnerArcs U y i j => head W.vertex x.1.1) u)
        (Sum.elim (fun x : InnerArcs U y i j => tail W.vertex x.1.1) d) +
      outerPathCount (Γ.upCrossings (W.bottomPigments y) i j \ U)
        (Γ'.downCrossings (W.topPigments y) i j \ U) (L₀.refs i j) (L₁.refs i j) u d +
      y.openCircleCount i j (L₀.refs i j) (L₁.refs i j) + Nat.card ι) := by
  classical
  have ho : y.IsOpenArcs i j := SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) hγ hγ'
  obtain ⟨s₀, t₀⟩ : y.startsAt i j 0 = Γ.upCrossings (W.bottomPigments y) i j ∧
      y.endsAt i j 0 = Γ.downCrossings (W.bottomPigments y) i j :=
    W.toSlab.startsAt_endsAt_bottom y
  obtain ⟨t₁, s₁⟩ : y.endsAt i j 1 = Γ'.upCrossings (W.topPigments y) i j ∧
      y.startsAt i j 1 = Γ'.downCrossings (W.topPigments y) i j :=
    W.toSlab.endsAt_startsAt_top y
  set R₀ := L₀.refs i j
  set R₁ := L₁.refs i j
  have r₀ : IsLevelReference R₀ (y.startsAt i j 0) (y.endsAt i j 0) := by
    rw [s₀, t₀]; exact h₀.refs i j hij
  have r₁ : IsLevelReference R₁ (y.endsAt i j 1) (y.startsAt i j 1) := by
    rw [s₁, t₁]; exact h₁.refs i j hij
  have hsys := W.toSlab.isArcSystem_open ho r₀ r₁
  let sR : ↥R₀ ⊕ ↥R₁ → (ℝ × ℝ) × ℝ := Sum.elim (fun r => (r.1.2, 0)) fun r => (r.1.1, 1)
  let tR : ↥R₀ ⊕ ↥R₁ → (ℝ × ℝ) × ℝ := Sum.elim (fun r => (r.1.1, 0)) fun r => (r.1.2, 1)
  let φ : InnerArcs U y i j ⊕ (OuterArcs U y i j ⊕ (↥R₀ ⊕ ↥R₁)) ≃
      y.PositiveSides i j ⊕ (↥R₀ ⊕ ↥R₁) :=
    (Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCompl fun x : y.PositiveSides i j => (head W.vertex x.1).1 ∈ U).sumCongr
        (Equiv.refl _))
  let sI : OuterArcs U y i j → (ℝ × ℝ) × ℝ := fun x => head W.vertex x.1.1
  let tI : OuterArcs U y i j → (ℝ × ℝ) × ℝ := fun x => tail W.vertex x.1.1
  have hφ : ∀ e, y.arcStart i j R₀ R₁ (φ e) =
        Sum.elim (fun x : InnerArcs U y i j => head W.vertex x.1.1) (Sum.elim sI sR) e ∧
      y.arcEnd i j R₀ R₁ (φ e) =
        Sum.elim (fun x : InnerArcs U y i j => tail W.vertex x.1.1) (Sum.elim tI tR) e := by
    rintro (e | e | e | e) <;>
      simp [φ, sI, tI, sR, tR, Colouring.arcStart, Colouring.arcEnd]
  obtain ⟨fine, heven⟩ := IsArcSystem.even_count_parts (hsys.congr φ.symm Function.injective_id
    (fun e => by simpa using ((hφ (φ.symm e)).1).symm)
    fun e => by simpa using ((hφ (φ.symm e)).2).symm) hu hd ru rd
  have total : y.openCircleCount i j R₀ R₁ = arcCircleCount
      (Sum.elim (fun x : InnerArcs U y i j => head W.vertex x.1.1) (Sum.elim sI sR))
      (Sum.elim (fun x : InnerArcs U y i j => tail W.vertex x.1.1) (Sum.elim tI tR)) :=
    arcCircleCount_congr φ Function.injective_id (fun e => (hφ e).1) fun e => (hφ e).2
  have hs : ∀ e, Sum.elim sI (Sum.elim sR d) (Equiv.sumAssoc _ _ _ e) =
      Sum.elim (Sum.elim sI sR) d e := by rintro ((e | e) | e) <;> rfl
  have ht : ∀ e, Sum.elim tI (Sum.elim tR u) (Equiv.sumAssoc _ _ _ e) =
      Sum.elim (Sum.elim tI tR) u e := by rintro ((e | e) | e) <;> rfl
  have outer := outerCircleCount_eq hW hU hΓ y ho
    (fine.congr (Equiv.sumAssoc _ _ _) Function.injective_id hs ht)
    (congrArg (· \ U) s₀.symm) (congrArg (· \ U) s₁.symm)
  rw [total, outerPathCount, ← outer,
    arcCircleCount_congr (Equiv.sumAssoc _ _ _) Function.injective_id hs ht]
  exact heven

section Match

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {δ : Fin Δ.numEdges → Finset (Fin N)} {δ' : Fin Δ'.numEdges → Finset (Fin N)}

/-- **The parity of the circles moves by a number of the contexts.** -/
theorem IsContext.exists_circleShift (C : IsContext U γ γ' δ δ') {L₀ L₁ M₀ M₁ : LevelData N}
    (h₀ : L₀.Fits γ) (h₁ : L₁.Fits γ') (k₀ : M₀.Fits δ) (k₁ : M₁.Fits δ') (hij : i < j) :
    ∃ n : ℕ, ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ'),
      T.IsRealizedBy U W → T.IsRealizedBy U V →
      ∀ (y : Colouring N W.toFoam) (y' : Colouring N V.toFoam),
        W.bottomPigments y = γ → W.topPigments y = γ' → V.bottomPigments y' = δ →
        V.topPigments y' = δ' → IsTwinColouring U y y' →
          Even (y.openCircleCount i j (L₀.refs i j) (L₁.refs i j) +
            y'.openCircleCount i j (M₀.refs i j) (M₁.refs i j) + n) := by
  classical
  -- the open ends over the disc are those of one pair of colourings
  let ends (z : ℝ) : Set (ℝ × ℝ) :=
    if z = 0 then Γ.downCrossings γ i j else Γ'.upCrossings γ' i j
  let starts (z : ℝ) : Set (ℝ × ℝ) :=
    if z = 0 then Γ.upCrossings γ i j else Γ'.downCrossings γ' i j
  have levels : ∀ (W : FoamBetween Γ Γ') (y : Colouring N W.toFoam), W.bottomPigments y = γ →
      W.topPigments y = γ' → ∀ z : ℝ, z = 0 ∨ z = 1 → y.endsAt i j z = ends z ∧
        y.startsAt i j z = starts z := by
    rintro W y rfl rfl z (rfl | rfl)
    · obtain ⟨s, t⟩ := W.toSlab.startsAt_endsAt_bottom y (i := i) (j := j)
      simpa [ends, starts] using ⟨t, s⟩
    · obtain ⟨t, s⟩ := W.toSlab.endsAt_startsAt_top y (i := i) (j := j)
      simpa [ends, starts] using ⟨t, s⟩
  by_cases hex : ∃ (T : LocalTerm N) (W : FoamBetween Γ Γ') (y : Colouring N W.toFoam),
      T.IsRealizedBy U W ∧ W.bottomPigments y = γ ∧ W.topPigments y = γ'
  swap
  · exact ⟨0, fun T W V hW _ y _ hb ht _ _ _ => absurd ⟨T, W, y, hW, hb, ht⟩ hex⟩
  obtain ⟨T₀, W₀, y₀, hW₀, hb₀, ht₀⟩ := hex
  have open' : ∀ {T : LocalTerm N} {W : FoamBetween Γ Γ'} (_ : T.IsRealizedBy U W)
      {y : Colouring N W.toFoam}, W.bottomPigments y = γ → W.topPigments y = γ' →
      y.IsOpenArcs i j ∧
      (range fun x : InnerArcs U y i j => tail W.vertex x.1.1) \
          (range fun x : InnerArcs U y i j => head W.vertex x.1.1) =
        {v | v.1 ∈ U ∧ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 ∈ ends v.2} ∧
      (range fun x : InnerArcs U y i j => head W.vertex x.1.1) \
          (range fun x : InnerArcs U y i j => tail W.vertex x.1.1) =
        {v | v.1 ∈ U ∧ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 ∈ starts v.2} := by
    intro T W hW y hb ht
    have ho : y.IsOpenArcs i j := SlabFoam.isOpenArcs_of_fillable (W := W.toSlab)
      (show IsFillable (W.bottomPigments y) by rw [hb]; exact C.fillable)
      (show IsFillable (W.topPigments y) by rw [ht]; exact C.fillableTop)
    obtain ⟨e₁, e₂⟩ := innerArc_ends (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hW)
      C.strict C.arcs y ho
    refine ⟨ho, e₁.trans (Set.ext fun v => ?_), e₂.trans (Set.ext fun v => ?_)⟩
    · exact and_congr_right fun _ => and_congr_right fun hz => by rw [(levels W y hb ht _ hz).1]
    · exact and_congr_right fun _ => and_congr_right fun hz => by rw [(levels W y hb ht _ hz).2]
  obtain ⟨ho, e₀, e₁⟩ := open' hW₀ hb₀ ht₀
  let A : Finset ((ℝ × ℝ) × ℝ) :=
    Finset.univ.image fun x : InnerArcs U y₀ i j => tail W₀.vertex x.1.1
  let B : Finset ((ℝ × ℝ) × ℝ) :=
    Finset.univ.image fun x : InnerArcs U y₀ i j => head W₀.vertex x.1.1
  let e : {v // v ∈ A \ B} ≃ {v // v ∈ B \ A} := Finset.equivOfCardEq (Finset.card_sdiff_comm
    ((Finset.card_image_of_injective _ (ho.end_injective.comp Subtype.val_injective)).trans
      (Finset.card_image_of_injective _ (ho.start_injective.comp Subtype.val_injective)).symm))
  let u : {v // v ∈ A \ B} → (ℝ × ℝ) × ℝ := Subtype.val
  let d : {v // v ∈ A \ B} → (ℝ × ℝ) × ℝ := fun r => (e r).1
  have hu : Function.Injective u := Subtype.val_injective
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have ru : range u = {v | v.1 ∈ U ∧ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 ∈ ends v.2} := by
    rw [← e₀, Subtype.range_coe]
    simp [A, B]
  have rd : range d = {v | v.1 ∈ U ∧ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 ∈ starts v.2} := by
    rw [← e₁, show range d = range (Subtype.val : {v // v ∈ B \ A} → _) from
      e.surjective.range_comp _, Subtype.range_coe]
    simp [A, B]
  refine ⟨outerPathCount (Γ.upCrossings γ i j \ U) (Γ'.downCrossings γ' i j \ U) (L₀.refs i j)
      (L₁.refs i j) u d +
    outerPathCount (Δ.upCrossings δ i j \ U) (Δ'.downCrossings δ' i j \ U) (M₀.refs i j)
      (M₁.refs i j) u d, fun T W V hW hV y y' hb ht hb' ht' htw => ?_⟩
  obtain ⟨hoW, f₀, f₁⟩ := open' hW hb ht
  choose f hf using C.exists_innerArc (i := i) (j := j) hW hV hb hb' htw
  have hoV : y'.IsOpenArcs i j := SlabFoam.isOpenArcs_of_fillable (W := V.toSlab)
    (show IsFillable (V.bottomPigments y') by rw [hb']; exact C.fillable')
    (show IsFillable (V.topPigments y') by rw [ht']; exact C.fillableTop')
  have hbij : Function.Bijective f :=
    ⟨fun a b e => Subtype.ext (hoW.start_injective ((hf a).1.symm.trans
      ((congrArg (fun x => head V.vertex x.1.1) e).trans (hf b).1))), fun b => by
      obtain ⟨a, ha, -⟩ := C.symm.exists_innerArc (i := i) (j := j) hV hW hb' hb htw.symm b
      exact ⟨a, Subtype.ext (hoV.start_injective ((hf a).1.trans ha))⟩⟩
  have hs : (range fun x : InnerArcs U y' i j => head V.vertex x.1.1) =
      range fun x : InnerArcs U y i j => head W.vertex x.1.1 := by
    rw [← hbij.2.range_comp]
    exact congrArg range (funext fun x => (hf x).1)
  have htl : (range fun x : InnerArcs U y' i j => tail V.vertex x.1.1) =
      range fun x : InnerArcs U y i j => tail W.vertex x.1.1 := by
    rw [← hbij.2.range_comp]
    exact congrArg range (funext fun x => (hf x).2)
  have inner : arcCircleCount (Sum.elim (fun x : InnerArcs U y' i j => head V.vertex x.1.1) u)
        (Sum.elim (fun x : InnerArcs U y' i j => tail V.vertex x.1.1) d) =
      arcCircleCount (Sum.elim (fun x : InnerArcs U y i j => head W.vertex x.1.1) u)
        (Sum.elim (fun x : InnerArcs U y i j => tail W.vertex x.1.1) d) :=
    arcCircleCount_congr ((Equiv.ofBijective f hbij).sumCongr (Equiv.refl _))
      Function.injective_id (by rintro (x | x); exacts [(hf x).1, rfl])
      (by rintro (x | x); exacts [(hf x).2, rfl])
  have key := even_openCircleCount (L₀ := L₀) (L₁ := L₁)
    (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hW) C.strict C.arcs y
    (by rw [hb]; exact C.fillable) (by rw [ht]; exact C.fillableTop) (by rw [hb]; exact h₀)
    (by rw [ht]; exact h₁) hij hu hd (ru.trans f₀.symm) (rd.trans f₁.symm)
  have key' := even_openCircleCount (L₀ := M₀) (L₁ := M₁)
    (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hV) C.strict C.arcs' y'
    (by rw [hb']; exact C.fillable') (by rw [ht']; exact C.fillableTop') (by rw [hb']; exact k₀)
    (by rw [ht']; exact k₁) hij hu hd (by rw [hs, htl]; exact ru.trans f₀.symm)
    (by rw [hs, htl]; exact rd.trans f₁.symm)
  rw [hb, ht] at key
  rw [hb', ht', inner] at key'
  obtain ⟨a, ha⟩ := key
  obtain ⟨b, hb⟩ := key'
  exact ⟨a + b - arcCircleCount (Sum.elim (fun x : InnerArcs U y i j => head W.vertex x.1.1) u)
    (Sum.elim (fun x : InnerArcs U y i j => tail W.vertex x.1.1) d) -
    Nat.card {v // v ∈ A \ B}, by omega⟩

open Classical in
/-- **Locality.**  The entries of all pieces in two contexts differ by one factor, a sign times
powers of differences of variables. -/
theorem IsContext.exists_ratio (C : IsContext U γ γ' δ δ') :
    ∃ κ : RatFunInt N, (∀ {K : Type} [Field K] {φ : MvPolynomial (Fin N) ℤ →+* K},
        (Function.Injective fun i => φ (MvPolynomial.X i)) → IsSpecialUnit φ κ) ∧
      ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ'), T.IsRealizedBy U W →
        T.IsRealizedBy U V → colourMatrix N V δ δ' = κ * colourMatrix N W γ γ' := by
  obtain ⟨L₀, h₀⟩ := exists_fits C.fillable
  obtain ⟨L₁, h₁⟩ := exists_fits C.fillableTop
  obtain ⟨M₀, k₀⟩ := exists_fits C.fillable'
  obtain ⟨M₁, k₁⟩ := exists_fits C.fillableTop'
  exact C.exists_ratio_of_circleShift h₀ h₁ k₀ k₁ fun p => C.exists_circleShift h₀ h₁ k₀ k₁ p.2

end Match

end FloerLinks.Locality

end

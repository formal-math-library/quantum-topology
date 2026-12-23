import Canon.Lemmas.InfinityCat.CompactObjects.LastVertexSlice
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverColimit
import Canon.Lemmas.InfinityCat.CompactObjects.Tower
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# From good vertices to good small diagrams

Let `π : K ⟶ D` be a family in a quasicategory over a `κ`-filtered base.  A diagram `q` in `D` is
good when the cocones under `q` with vertex in the family are eventually trivial over `K`: the
colimit of the spaces of such cocones is contractible.  A diagram with fewer than `κ` cells is
good as soon as its vertices are, and then restriction between two such diagrams is eventually
trivial (compare Lurie, *Higher topos theory*, Proposition 5.3.4.13).

## Main definitions and results

* `InfinityCat.IsGoodDiagram`: the property.
* `InfinityCat.IsGoodDiagram.of_vertices`: small diagrams with good vertices are good.
* `InfinityCat.IsGoodDiagram.eventuallyTrivial_restrict`: restriction between good diagrams.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D K N N' : SSet.{u}} {π : K ⟶ D}

/-- The cocones under `q` with vertex in the family `π` are eventually trivial over the base. -/
def IsGoodDiagram (π : K ⟶ D) (q : N ⟶ D) : Prop :=
  EventuallyTrivial (sliceOver.proj π q) (𝟙 K)

namespace IsGoodDiagram

variable [Quasicategory D] [Quasicategory K]

omit [Quasicategory D] [Quasicategory K] in
/-- An empty diagram is good. -/
theorem of_isEmpty (hN : ∀ d, IsEmpty (N.obj d)) (q : N ⟶ D) : IsGoodDiagram π q :=
  EventuallyTrivial.of_rlp fun _ => sliceOver.hasLiftingProperty_proj_of_isEmpty hN _

/-- A diagram is good if the restriction to a good part of it is eventually trivial. -/
theorem of_restrict (i : N' ⟶ N) [Mono i] {q : N ⟶ D} {q' : N' ⟶ D} (h : i ≫ q = q')
    (hq' : IsGoodDiagram π q')
    (hi : EventuallyTrivial (sliceOver.restrict π i h) (sliceOver.proj π q')) :
    IsGoodDiagram π q := by
  rw [IsGoodDiagram, ← sliceOver.restrict_proj i h]
  exact EventuallyTrivial.comp (sliceOver.leftFibrations_restrict i h)
    sliceOver.leftFibrations_proj ((leftHornInclusions.{u}.rlp).id_mem K)
    (by rwa [Category.comp_id]) hq'

/-- Restriction between good diagrams is eventually trivial. -/
theorem eventuallyTrivial_restrict (i : N' ⟶ N) [Mono i] {q : N ⟶ D} {q' : N' ⟶ D}
    (h : i ≫ q = q') (hq : IsGoodDiagram π q) (hq' : IsGoodDiagram π q') :
    EventuallyTrivial (sliceOver.restrict π i h) (sliceOver.proj π q') :=
  EventuallyTrivial.of_comp (sliceOver.leftFibrations_restrict i h) sliceOver.leftFibrations_proj
    (by rwa [sliceOver.restrict_proj]) hq'

/-- Goodness does not see an isomorphism of diagrams. -/
theorem of_isIso (i : N' ⟶ N) [IsIso i] {q : N ⟶ D} {q' : N' ⟶ D} (h : i ≫ q = q')
    (hq' : IsGoodDiagram π q') : IsGoodDiagram π q :=
  have := sliceOver.isIso_restrict (π := π) i h
  of_restrict i h hq' (EventuallyTrivial.of_rlp fun _ => inferInstance)

/-- A simplex with good last vertex is good. -/
theorem of_lastVertex (d : ℕ) (q : Δ[d] ⟶ D)
    (h : IsGoodDiagram π
      ((const (stdSimplex.obj₀Equiv.symm (Fin.last d)) : Δ[0] ⟶ Δ[d]) ≫ q)) :
    IsGoodDiagram π q := by
  have : Mono (const (stdSimplex.obj₀Equiv.symm (Fin.last d)) : Δ[0] ⟶ (Δ[d] : SSet.{u})) :=
    ⟨fun f g _ => SSet.stdSimplex.isTerminalObj₀.hom_ext f g⟩
  exact of_restrict _ rfl h (sliceOver.eventuallyTrivial_lastVertex d q)

/-- The filtration of a simplicial set by its skeleta. -/
noncomputable abbrev stage (X : SSet.{u}) (d : ℕ) : X.Subcomplex :=
  skeletonOfMono (⊥ : X.Subcomplex).ι d

omit [Quasicategory D] [Quasicategory K] in
/-- A stage that contains all nondegenerate simplices is everything. -/
theorem stage_eq_top {X : SSet.{u}} {d : ℕ} (h : ∀ n, (X.nonDegenerate n).Nonempty → n < d) :
    stage X d = ⊤ :=
  top_le_iff.1 ((Subcomplex.le_iff_contains_nonDegenerate _ _).2 fun n x _ => by
    rw [mem_skeletonOfMono_obj_iff_of_nonDegenerate]
    exact Or.inr (h n ⟨x.1, x.2⟩))

variable {κ : Cardinal.{w}}

/-- Each skeleton of a diagram with good vertices and fewer than `κ` cells in each dimension is
good. -/
theorem stage_of_vertices (hK : IsCardinalFiltered κ K) (hκ : κ.IsRegular) (d : ℕ) :
    ∀ {X : SSet.{u}} (q : X ⟶ D), (∀ a : X _⦋0⦌, IsGoodDiagram π ((const a : Δ[0] ⟶ X) ≫ q)) →
      (∀ n, HasCardinalLT (X.nonDegenerate n) κ) → IsGoodDiagram π ((stage X d).ι ≫ q) := by
  induction d with
  | zero =>
    intro X q _ _
    refine of_isEmpty (N := (stage X 0 : SSet.{u})) (fun m => ⟨fun x => ?_⟩) _
    obtain ⟨x, hx⟩ := x
    rw [stage, skeletonOfMono_zero] at hx
    obtain ⟨⟨y, hy⟩, -⟩ := hx
    exact hy.elim
  | succ d ih =>
    intro X q hv hX
    let i := (⊥ : X.Subcomplex).ι
    have hvq : ∀ {Y : SSet.{u}} (f : Y ⟶ X) (a : Y _⦋0⦌),
        IsGoodDiagram π ((const a : Δ[0] ⟶ Y) ≫ f ≫ q) := fun f a => by
      rw [← Category.assoc, const_comp]
      exact hv _
    have hbd : ∀ f : (∂Δ[d] : SSet.{u}) ⟶ X, IsGoodDiagram π (f ≫ q) := fun f => by
      have htop : stage (∂Δ[d] : SSet.{u}) d = ⊤ := stage_eq_top fun n ⟨y, hy⟩ =>
        dim_lt_of_nonDegenerate (X := (∂Δ[d] : SSet.{u})) ⟨y, hy⟩ d
      have : IsIso (stage (∂Δ[d] : SSet.{u}) d).ι := by
        rw [htop]
        exact (Subcomplex.topIso _).isIso_hom
      exact of_isIso (stage (∂Δ[d] : SSet.{u}) d).ι rfl
        (ih (f ≫ q) (hvq f) fun n => hasCardinalLT_of_finite _ κ hκ.aleph0_le)
    let r := relativeCellComplexOfMono.r i d
    let b := relativeCellComplexOfMono.b i d
    let t := relativeCellComplexOfMono.t i d
    have sq : IsPushout t (relativeCellComplexOfMono.l i d) r b :=
      relativeCellComplexOfMono.isPushout i d
    let q₁ := (stage X (d + 1)).ι ≫ q
    have h₀ : IsGoodDiagram π (r ≫ q₁) := by
      have e : r ≫ q₁ = (stage X d).ι ≫ q := by
        rw [← Category.assoc]
        rfl
      rw [e]
      exact ih q hv hX
    let c' (c : relativeCellComplexOfMono.Cell i d) : Δ[d] ⟶ (stage X (d + 1) : SSet.{u}) :=
      Sigma.ι (fun _ : relativeCellComplexOfMono.Cell i d => (Δ[d] : SSet.{u})) c ≫ b
    refine of_restrict r rfl h₀ (EventuallyTrivial.of_family hK hκ
      (ι := relativeCellComplexOfMono.Cell i d)
      ((hX d).of_injective (fun c => ⟨c.simplex, c.nonDegenerate⟩)
        fun c c' h => relativeCellComplexOfMono.Cell.ext (congrArg Subtype.val h))
      (fun c => sliceOver.restrict π (∂Δ[d].ι) (q := Sigma.ι
        (fun _ : relativeCellComplexOfMono.Cell i d => (Δ[d] : SSet.{u})) c ≫ b ≫ q₁) rfl)
      (fun c => sliceOver.proj π _)
      (fun c => sliceOver.restrict π (Sigma.ι
        (fun _ : relativeCellComplexOfMono.Cell i d => (∂Δ[d] : SSet.{u})) c ≫ t)
        (by rw [Category.assoc, sq.w_assoc, Sigma.ι_map_assoc]))
      (fun c => sliceOver.restrict π (c' c) (Category.assoc _ _ _))
      (fun c => sliceOver.restrict_proj _ _) (fun c => ?_) ?_ ?_
      (sliceOver.leftFibrations_restrict r rfl) sliceOver.leftFibrations_proj
      (fun c => sliceOver.leftFibrations_restrict _ rfl)
      (fun c => sliceOver.leftFibrations_proj) fun c => ?_)
    · have hcongr {i i' : (∂Δ[d] : SSet.{u}) ⟶ (stage X (d + 1) : SSet.{u})}
          {q' : (∂Δ[d] : SSet.{u}) ⟶ D} (e : i = i') {h : i ≫ q₁ = q'} {h' : i' ≫ q₁ = q'} :
          sliceOver.restrict π i h = sliceOver.restrict π i' h' := by
        subst e
        rfl
      rw [sliceOver.restrict_comp, sliceOver.restrict_comp]
      refine hcongr ?_
      rw [Category.assoc, sq.w, Sigma.ι_map_assoc]
    · intro Z a g hg
      obtain ⟨f, hf, hfg⟩ := sliceOver.exists_glue sq q₁ a g hg fun c => by
        simpa only [Category.assoc, sliceOver.restrict_proj] using
          congrArg (· ≫ sliceOver.proj π _) (hg c)
      exact ⟨f, hf, hfg⟩
    · exact fun f f' h hc => sliceOver.glue_ext sq q₁ f f' h hc
    · refine eventuallyTrivial_restrict _ rfl (of_lastVertex d _ ?_) ?_
      · rw [show Sigma.ι (fun _ : relativeCellComplexOfMono.Cell i d => (Δ[d] : SSet.{u})) c ≫
          b ≫ q₁ = (c' c ≫ (stage X (d + 1)).ι) ≫ q by simp [c', q₁, Category.assoc]]
        exact hvq _ _
      · rw [show ∂Δ[d].ι ≫ Sigma.ι (fun _ : relativeCellComplexOfMono.Cell i d => (Δ[d] : SSet.{u}))
          c ≫ b ≫ q₁ = (∂Δ[d].ι ≫ c' c ≫ (stage X (d + 1)).ι) ≫ q by simp [c', q₁, Category.assoc]]
        exact hbd _

/-- A diagram with fewer than `κ` cells and good vertices over a `κ`-filtered base is good. -/
theorem of_vertices (hK : IsCardinalFiltered κ K) (hκ : κ.IsRegular) {X : SSet.{u}} (q : X ⟶ D)
    (hv : ∀ a : X _⦋0⦌, IsGoodDiagram π ((const a : Δ[0] ⟶ X) ≫ q))
    (hX : HasCardinalLT (Σ n, X.nonDegenerate n) κ) : IsGoodDiagram π q := by
  have hX' : ∀ n, HasCardinalLT (X.nonDegenerate n) κ := fun n =>
    hX.of_injective (fun x => (⟨n, x⟩ : Σ n, X.nonDegenerate n)) fun a b h => by simpa using h
  have hstage := fun d => stage_of_vertices hK hκ d q hv hX'
  obtain hκ₀ | hκ₀ := hκ.aleph0_le.eq_or_lt
  · have : Finite (Σ n, X.nonDegenerate n) := (hasCardinalLT_aleph0_iff _).1 (by rwa [hκ₀])
    obtain ⟨d, hd⟩ := (Set.finite_range fun s : Σ n, X.nonDegenerate n => s.1).bddAbove
    have htop : stage X (d + 1) = ⊤ := stage_eq_top fun n ⟨x, hx⟩ =>
      Nat.lt_succ_of_le (hd ⟨⟨n, x, hx⟩, rfl⟩)
    have : IsIso (stage X (d + 1)).ι := by
      rw [htop]
      exact (Subcomplex.topIso X).isIso_hom
    exact of_isIso _ rfl (hstage (d + 1))
  · let R := relativeCellComplexOfMono (⊥ : X.Subcomplex).ι
    let c : Cocone R.F := Cocone.mk X R.incl
    let f (m : ℕ) := sliceOver.restrict π (R.F.map (homOfLE m.le_succ))
      (q := (stage X (m + 1)).ι ≫ q) (q' := (stage X m).ι ≫ q) (c.w_assoc _ q)
    refine of_restrict (stage X 0).ι rfl (hstage 0) (EventuallyTrivial.of_tower hK hκ hκ₀ f
      (fun m => sliceOver.proj π _) (fun m => sliceOver.restrict_proj _ _)
      (fun m => sliceOver.restrict π (stage X m).ι rfl) (fun m => ?_)
      (fun a ha => sliceOver.exists_glue_seq R.isColimit q a ha)
      (fun h h' e => sliceOver.glue_seq_ext R.isColimit q h h' e)
      (fun m => ?_) (fun m => sliceOver.leftFibrations_restrict _ _)
      (fun m => sliceOver.leftFibrations_proj) (fun m => ?_))
    · exact (sliceOver.restrict_comp _ _ _ _).trans
        (sliceOver.restrict_congr (c.w (homOfLE m.le_succ))
          ((Category.assoc _ _ _).trans (c.w_assoc (homOfLE m.le_succ) q)))
    · have : Mono (R.F.map (homOfLE (Nat.le_succ m) : m ⟶ m + 1)) :=
        inferInstanceAs (Mono (Subcomplex.homOfLE
          ((skeletonOfMono (⊥ : X.Subcomplex).ι).monotone m.le_succ)))
      exact @sliceOver.leftFibrations_restrict _ _ _ _ _ _ _ _ this _ _
    · have : Mono (R.F.map (homOfLE (Nat.le_succ m) : m ⟶ m + 1)) :=
        inferInstanceAs (Mono (Subcomplex.homOfLE
          ((skeletonOfMono (⊥ : X.Subcomplex).ι).monotone m.le_succ)))
      exact @eventuallyTrivial_restrict _ _ _ _ _ _ _ _ this _ _ _ (hstage (m + 1)) (hstage m)

end IsGoodDiagram

end InfinityCat

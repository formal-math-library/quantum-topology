import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.Filtered.PullbackDescent
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction
import Canon.Lemmas.FurtherNotions.PointCompact.CorepresentedStart

/-!
# Left fibrations with an atlas of compact affines are accessible

A left fibration corepresented by a `κ`-compact object takes colimits of small `κ`-filtered
diagrams to colimits.  If every point of a left fibration receives an edge from one of a family of
left fibrations over it, and these and their fibre products in pairs take a colimit to a colimit,
so does the left fibration.  Hence a left fibration in which every point receives an edge from one
of a small set of points with affine slices is accessible, over a quasicategory all of whose
objects are compact for some cardinal.

See more: Lurie, *Higher topos theory*, Proposition 5.4.2.2.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_of_isCardinalCompact`: corepresented left fibrations.
* `LanglandsSpectral.isWeakEquivalence_start_of_family`: descent along a family.
* `LanglandsSpectral.exists_isWeakEquivalence_start_of_atlas`: accessibility.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A K P Z : SSet.{u}} [Quasicategory A]

/-- **A left fibration with an initial point over a compact object takes filtered colimits to
colimits.** -/
theorem isWeakEquivalence_start_of_isCardinalCompact {κ : Cardinal.{w}}
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K) {h : K ⊗ Δ[1] ⟶ A}
    {x : A _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) {q : P ⟶ A} (hq : leftFibrations q)
    {v : P _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v)
    (ha : SSet.IsCardinalCompact.{w} κ (q.app _ v)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd q
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  obtain ⟨c, hcyl, hapex⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  have hc : SSet.IsColimitCocone c := InfinityCat.IsColimitCocone.sset (by rwa [hcyl, hapex])
  exact (FurtherNotions.isWeakEquivalence_start_iff_of_isStronglyInitial c hcyl hq hv).2
    (ha K inferInstance _ c hK hc)

omit [Quasicategory A] in
/-- **Filtered colimits descend along families.**  A left fibration takes a cocone on a filtered
diagram to a colimit when a family of left fibrations over it through which all its points lift
does, with the fibre products in pairs. -/
theorem isWeakEquivalence_start_of_family [Quasicategory K] {ι : Type*} {Y : ι → SSet.{u}}
    {p : Z ⟶ A} (hp : leftFibrations p) (a : ∀ i, Y i ⟶ Z) (hal : ∀ i, leftFibrations (a i))
    (hs : ∀ z : Z _⦋0⦌, ∃ (i : ι) (y : Y i _⦋0⦌), (a i).app _ y = z) {h : K ⊗ Δ[1] ⟶ A}
    {x : A _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hK : ∀ (B : SSet.{u}) [B.Finite] (s : B ⟶ K), ∃ (v : K _⦋0⦌) (H : B ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (h₁ : ∀ i, HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (a i ≫ p) (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (h₂ : ∀ i j, HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (pullback.snd (a i) (a j) ≫ a j ≫ p)
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  refine isWeakEquivalence_start_of_eventuallyTrivial hp hx hK fun z hz => ?_
  obtain ⟨i, y₁, hy₁⟩ := hs z
  have hx₀ : ι₁ ≫ h = const (p.app _ z) := by rw [hz, hx]
  have hx₁ : ι₁ ≫ h = const ((a i ≫ p).app _ y₁) := by rw [hx₀, ← hy₁]; rfl
  have hp₁ : leftFibrations (a i ≫ p) := (hal i).comp hp
  have hπ := leftFibrations_conePointsBase (h := h) hp hx₀
  let A₁ := conePointsMap (h := h) (a i) (p := a i ≫ p) rfl hy₁
  have hA₁ : leftFibrations A₁ := leftFibrations_conePointsMap (a i) rfl _ (hal i)
  have tA : ∀ n, EventuallyTrivialAt A₁ (conePointsBase p h z) n := fun n =>
    EventuallyTrivialAt.of_vertexLifts fun k w _ => by
      -- the start of the path lifts to a member, and with it the path
      obtain ⟨j, s, hs'⟩ := hs (yonedaEquiv (ι₀ ≫ conePointsEval w))
      obtain ⟨L, hL, -⟩ := (hal j).exists_homotopy_lift₀ (conePointsEval w) (const s)
        (by rw [const_comp, hs', ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
      obtain ⟨y₂, hy₂⟩ : ∃ y₂, ι₁ ≫ L = const y₂ :=
        ⟨yonedaEquiv (ι₁ ≫ L), by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
      have hbz : (a j).app _ y₂ = z := by
        have := congrArg (ι₁ ≫ ·) hL
        rw [reassoc_of% hy₂, ι₁_conePointsEval, const_comp] at this
        simpa [yonedaEquiv_const] using congrArg yonedaEquiv this
      have sq := IsPullback.of_hasPullback (a i) (a j)
      have hp₂ : leftFibrations (a j ≫ p) := (hal j).comp hp
      have hβl : leftFibrations (pullback.snd (a i) (a j)) :=
        MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq (hal i)
      have hY : leftFibrations (pullback.snd (a i) (a j) ≫ a j ≫ p) := hβl.comp hp₂
      have hα : pullback.fst (a i) (a j) ≫ a i ≫ p = pullback.snd (a i) (a j) ≫ a j ≫ p := by
        rw [reassoc_of% sq.w]
      let y := yonedaEquiv (sq.lift (const y₁ : (Δ[0] : SSet.{u}) ⟶ _) (const y₂)
        (by rw [const_comp, const_comp, hy₁, hbz]))
      have hy₁' : (pullback.fst (a i) (a j)).app _ y = y₁ := by
        rw [← yonedaEquiv_comp, sq.lift_fst, yonedaEquiv_const]
      have hy₂' : (pullback.snd (a i) (a j)).app _ y = y₂ := by
        rw [← yonedaEquiv_comp, sq.lift_snd, yonedaEquiv_const]
      have hx₂ : ι₁ ≫ h = const ((a j ≫ p).app _ y₂) := by rw [hx₀, ← hbz]; rfl
      have hxY : ι₁ ≫ h = const ((pullback.snd (a i) (a j) ≫ a j ≫ p).app _ y) := by
        rw [hx₂, ← hy₂']; rfl
      refine ⟨_, _, conePointsMap (h := h) _ rfl hy₂', conePointsMap _ hα hy₁',
        conePointsMap (a j) rfl hbz, (isPullback_conePointsMap sq rfl rfl hα rfl _ _ _ _).flip,
        leftFibrations_conePointsMap (a j) rfl _ (hal j), ?_,
        conePointsMk L (w ≫ conePointsBase p h z)
          (by rw [reassoc_of% hL, conePointsEval_comp]) hy₂, conePoints_hom_ext ?_ ?_⟩
      · rw [conePointsMap_base]
        refine EventuallyTrivialAt.of_comp (leftFibrations_conePointsMap _ rfl _ hβl)
          (leftFibrations_conePointsBase hp₂ hx₂) ?_
          (eventuallyTrivial_conePointsBase hp₂ hK (h₁ j) _ hx₂ _)
        rw [conePointsMap_base]
        exact eventuallyTrivial_conePointsBase hY hK (h₂ i j) _ hxY _
      · rw [conePointsEval_map, conePointsEval_mk, hL]
      · rw [Category.assoc, conePointsMap_base, conePointsMk_base]
  have t₁ := eventuallyTrivial_conePointsBase hp₁ hK (h₁ i) _ hx₁
  rw [← conePointsMap_base (a i) rfl hy₁] at t₁
  rintro (_ | n)
  · refine EventuallyTrivialAt.of_comp_left (fun k v _ => ?_) (t₁ 0)
    exact ⟨{ app := fun d => ↾fun y => absurd y.2 (by simp)
             naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun y =>
              absurd y.2 (by simp) }, boundary.hom_ext₀⟩
  · exact EventuallyTrivialAt.succ_of_source hA₁ hπ (tA 0) (tA n) (t₁ (n + 1))

/-- **A left fibration with a small affine atlas is accessible.**  If every point receives an
edge from one of a small family of points whose slices are affine over it, and every object of
the base is compact for some regular cardinal, the colimits of small diagrams filtered for one
regular cardinal go to colimits. -/
theorem exists_isWeakEquivalence_start_of_atlas {p : Z ⟶ A} (hp : leftFibrations p) {ι : Type*}
    [Small.{w} ι] (u : ι → Z _⦋0⦌) (hu : ∀ z : Z _⦋0⦌, ∃ i, Nonempty (Edge (u i) z))
    (haff : ∀ i, DerivedGeometry.IsAffineMorphism
      (altSlice.forget (const (u i) : Δ[0] ⟶ Z)))
    (hcpt : ∀ b : A _⦋0⦌, ∃ κ : Cardinal.{w}, κ.IsRegular ∧ SSet.IsCardinalCompact.{w} κ b) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ {K : SSet.{u}} [∀ n, Small.{w} (K.obj n)]
      (h : K ⊗ Δ[1] ⟶ A) (x : A _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K →
        InfinityCat.IsColimitCocone h x →
          HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
            (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have := hp.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration p
  let a := fun i => altSlice.forget (const (u i) : Δ[0] ⟶ Z)
  have hal : ∀ i, leftFibrations (a i) := fun i => altSlice.leftFibrations_forget _
  choose s hs hsu using fun i => DerivedGeometry.exists_slice_vertex (u i)
  choose v hv using fun ij : ι × ι =>
    (haff ij.2).exists_isStronglyInitial_pullback (hal ij.1) (hs ij.1)
  -- one cardinal for the corepresenting objects
  let b : ι ⊕ ι × ι → A _⦋0⦌ := Sum.elim (fun i => (a i ≫ p).app _ (s i))
    (fun ij => (pullback.snd (a ij.1) (a ij.2) ≫ a ij.2 ≫ p).app _ (v ij))
  choose κb hκb hb using fun i => hcpt (b i)
  obtain ⟨κ, hκ, hκle⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    fun i => (κb i).out
  have hle : ∀ i, κb i ≤ κ := fun i => by
    simpa using ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hκle i)).le
  refine ⟨κ, hκ, fun {K} _ h x hK hh => ?_⟩
  have : Quasicategory K := hK.1
  refine isWeakEquivalence_start_of_family hp a hal (fun z => ?_) hh.1
    (fun B _ t => hK.exists_homotopy_const hκ.aleph0_le B t) (fun i => ?_) (fun i j => ?_)
  · obtain ⟨i, ⟨e⟩⟩ := hu z
    obtain ⟨y, -, hy, -⟩ :=
      SSet.leftFibrations.exists_edge_lift (q := a i) (hal i) (s i) (e.ofEq (hsu i).symm rfl)
    exact ⟨i, y, hy⟩
  · exact isWeakEquivalence_start_of_isCardinalCompact hK hh ((hal i).comp hp) (hs i)
      (isCardinalCompact_of_le (hle (.inl i)) (hb (.inl i)))
  · exact isWeakEquivalence_start_of_isCardinalCompact hK hh
      (leftFibrations.comp (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ (hal i))
        ((hal j).comp hp))
      (hv (i, j)) (isCardinalCompact_of_le (hle (.inr (i, j))) (hb (.inr (i, j))))

end LanglandsSpectral

end

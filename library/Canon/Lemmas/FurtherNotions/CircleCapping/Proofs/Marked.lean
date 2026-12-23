/-
Complex structures with given annuli, modulo isotopy.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.AnnulusTopology
import Canon.Lemmas.FurtherNotions.CircleCapping.Capped
import Canon.Lemmas.FurtherNotions.CircleCapping.Continuation
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Teichmuller

/-!
# Complex structures with annuli are trivially fibrant

The complex structures for which some ends extend to holomorphic annuli are, up to isotopy, those
that are fixed on model annuli.

## Main results

* `FurtherNotions.CircleCapping.IsModel.trivialFibrations_capped`
-/

open Set Function Filter Topology Manifold Opposite Simplicial OpenClosedTFT
open CategoryTheory CartesianMonoidalCategory StableMappingClass.Classifying
open StatementNotions.OpenModuli
open scoped ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

section Change

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {J₀ J₁ : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  {K K' : Set M} {n : ℕ}
  {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- A family that is fixed on a set is fixed on every smaller set. -/
theorem isRelComplexFamily_of_subset (hK : K ⊆ K')
    (h₁ : IsRelComplexFamily (n := 0) J₀ K fun _ => J₁) (hJ : IsRelComplexFamily J₁ K' J) :
    IsRelComplexFamily J₀ K J := by
  have b₀ : ExtendedSimplex 0 := ⟨fun _ => 1, by simp⟩
  refine ⟨hJ.isComplexFamily, fun b x v => ?_, fun b x hx =>
    (hJ.eq_of_mem b x (hK hx)).trans (h₁.eq_of_mem b₀ x hx)⟩
  obtain ⟨s, t, ht, h⟩ := hJ.oriented b x v
  obtain ⟨s', t', ht', h'⟩ := h₁.oriented b₀ x v
  exact ⟨s + t * s', t * t', mul_pos ht ht', by rw [h, h']; module⟩

/-- A family that agrees with another structure on a larger set is fixed there. -/
theorem isRelComplexFamily_union (h₁ : IsRelComplexFamily (n := 0) J₀ K fun _ => J₁)
    (hJ : IsRelComplexFamily J₀ K J) {A : Set M} (hA : ∀ b, ∀ x ∈ A, J b x = J₁ x) :
    IsRelComplexFamily J₁ (K ∪ A) J := by
  have b₀ : ExtendedSimplex 0 := ⟨fun _ => 1, by simp⟩
  refine ⟨hJ.isComplexFamily, fun b x v => ?_, fun b x hx => hx.elim
    (fun hx => (hJ.eq_of_mem b x hx).trans (h₁.eq_of_mem b₀ x hx).symm) (hA b x)⟩
  obtain ⟨s, t, ht, h⟩ := hJ.oriented b x v
  obtain ⟨s', t', ht', h'⟩ := h₁.oriented b₀ x v
  obtain ⟨s'', t'', ht'', h''⟩ := SurfaceFamily.exists_eq_smul_add_smul_of_eq ht' h'
  exact ⟨s + t * s'', t * t'', mul_pos ht ht'', by rw [h, h'']; module⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem mem_isotopyGroup_of_subset (hK : K ⊆ K') {φ : Equiv.Perm M}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) K') : φ ∈ isotopyGroup (𝓡∂ 2) K := by
  obtain ⟨F, h0, h1, h⟩ := hφ
  exact ⟨F, h0, h1, fun t x hx => h t x (hK hx)⟩

/-- Structures that are fixed on a set as structures that are fixed on a smaller set. -/
def relax (hK : K ⊆ K') (h₁ : IsRelComplexFamily (n := 0) J₀ K fun _ => J₁) :
    markedStructures J₁ K' ⟶ markedStructures J₀ K where
  app d := ↾(Quotient.map (fun J => ⟨J.1, isRelComplexFamily_of_subset hK h₁ J.2⟩)
    fun J J' ⟨φ, hφ, h⟩ => ⟨fun b => ⟨φ b, mem_isotopyGroup_of_subset hK (φ b).2⟩, hφ, h⟩)
  naturality d d' θ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl

theorem injective_relax (hK : K ⊆ K') (h₁ : IsRelComplexFamily (n := 0) J₀ K fun _ => J₁)
    (h : ∀ φ ∈ isotopyGroup (𝓡∂ 2) K,
      ∀ J J' : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsRelComplexFamily (n := 0) J₁ K' (fun _ => J) →
      IsRelComplexFamily (n := 0) J₁ K' (fun _ => J') →
      (∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J' x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v)) →
      φ ∈ isotopyGroup (𝓡∂ 2) K') (d : SimplexCategoryᵒᵖ) : Injective ((relax hK h₁).app d) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  obtain ⟨φ, hφ, e⟩ := Quotient.exact (s := markedSetoid J₀ K d) hxy
  have hx : IsRelComplexFamily J₁ K' (toFamily x) := x.2
  have hy : IsRelComplexFamily J₁ K' (toFamily y) := y.2
  refine Quotient.sound (s := markedSetoid J₁ K' d) ⟨fun b => ⟨φ b, h _ (φ b).2 _ _ (hx.member b)
    (hy.member b) fun p v => ?_⟩, hφ, e⟩
  have e' : pullbackEnd (fun b x => (φ b : Equiv.Perm M) x) (toFamily x) = toFamily y := e
  rw [← e']
  exact mfderiv_pullbackEnd (isEmbeddingFamily_of_isSimplex hφ) b p v

end Change

section Annuli

/-- Unique continuation for a holomorphic map that is the identity near a point. -/
theorem comp_eq_of_eventually_eq {S T : Type} [TopologicalSpace S] [PreconnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [T2Space T] [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] {c : S → T}
    (hc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ c) (hi : Injective c) {φ : T → T}
    (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    {J J' : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily (n := 0) fun _ => J) (hJ' : IsComplexFamily (n := 0) fun _ => J')
    (h : ∀ x, J' (c x) = J (c x))
    (hφJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J' x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v))
    {x₀ : S} (h₀ : φ ∘ c =ᶠ[𝓝 x₀] c) : φ ∘ c = c := by
  have b : ExtendedSimplex 0 := ⟨fun _ => 1, by simp⟩
  have hc' := IsEmbeddingFamily.const 0 hc hi
  have h1 := fun x v => mfderiv_pullbackEnd (J := fun _ => J') hc' b x v
  refine eq_of_eventually_eq (I := pullbackEnd (fun _ => c) (fun _ => J') b)
    (hJ'.pullback hc') hJ
    (fun x => IsLocalDiffeomorphAt.comp _ _ (hc x) (hφ (c x))) hc (fun x v => ?_) (fun x v => ?_) h₀
  · have h2 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ ∘ c) x = (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (c x)).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) c x) :=
      mfderiv_comp x (hφ.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)
    rw [h2]
    exact (congrArg _ (h1 x v)).trans (hφJ _ _)
  · exact (h1 x v).trans (DFunLike.congr_fun (h x) _)

variable {L : Type u} {α β : OpenClosedBoundary L} {κ : Type} {Y : SurfaceFamily α β 0}
  {s : κ → Fin α.numOpen ⊕ Fin β.numOpen} {g : κ → EuclideanHalfSpace 2 → Y.carrier} {n : ℕ}

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

/-- The annuli are collars near the ends. -/
theorem AreAnnuli.mem_collars (hg : AreAnnuli Y s g) (k : κ) {x : EuclideanHalfSpace 2}
    (h : 20 < ‖x.1‖) (h' : ‖x.1‖ < 160) : g k x ∈ Y.collars := by
  obtain ⟨R, ρ, o, e, hR, hρ, he, hYe, hg⟩ := hg
  have hx : ‖x.1‖ = 20 * ‖(dilate.symm x).1‖ := by
    rw [← norm_dilate, dilate.apply_symm_apply]
  have h0 : 0 < ‖(dilate.symm x).1‖ := by linarith
  have hz := halfTurn_mem (z := dilate.symm x) (by linarith) (by linarith)
  have h1 := hg.eq_end k _ hz.1 hz.2.le
  rw [halfTurn_halfTurn (norm_pos_iff.1 h0), dilate.apply_symm_apply] at h1
  rw [h1, ← hYe _ _ hz.1 hz.2]
  rcases s k with i | i
  exacts [.inl (mem_iUnion.2 ⟨i, _, rfl⟩), .inr (mem_iUnion.2 ⟨i, _, rfl⟩)]

/-- The annulus as a surface. -/
abbrev openAnnulus : TopologicalSpace.Opens (EuclideanHalfSpace 2) := ⟨annulus 1, isOpen_annulus 1⟩

instance : PreconnectedSpace openAnnulus :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_annulus (by norm_num))

theorem AreAnnuli.isLocalDiffeomorph (hg : AreAnnuli Y s g) (k : κ) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : openAnnulus => g k x := by
  obtain ⟨R, ρ, o, e, hR, hρ, he, hYe, hg⟩ := hg
  exact fun x => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val _ x)
    (hg.isLocalDiffeomorphAt k x ⟨hρ.trans x.2.1, x.2.2⟩)

theorem AreAnnuli.injective (hg : AreAnnuli Y s g) (k : κ) :
    Injective fun x : openAnnulus => g k x := by
  obtain ⟨R, ρ, o, e, hR, hρ, he, hYe, hg⟩ := hg
  exact fun x y h => Subtype.ext
    (hg.eq_of_eq k k x ⟨hρ.trans x.2.1, x.2.2⟩ y ⟨hρ.trans y.2.1, y.2.2⟩ h).2

/-- **Isotopies that respect structures with the same annuli** fix the annuli. -/
theorem AreAnnuli.apply_eq (hg : AreAnnuli Y s g) {φ : Equiv.Perm Y.carrier}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) (Y.collars ∪ {x | IsExceptional x}))
    {J J' : ∀ x : Y.carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily (n := 0) fun _ => J) (hJ' : IsComplexFamily (n := 0) fun _ => J') {k : κ}
    (h : ∀ x ∈ annulus 1, J' (g k x) = J (g k x))
    (hφJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J' x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v))
    {x : EuclideanHalfSpace 2} (hx : x ∈ annulus 1) : φ (g k x) = g k x := by
  have hφ' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ :=
    (isEmbeddingFamily_of_isSimplex (n := 0) (isSimplex_const ⟨φ, hφ⟩)).isLocalDiffeomorph_apply
      default
  have hz : 20 < ‖(dilate (middlePoint 0).1).1‖ ∧ ‖(dilate (middlePoint 0).1).1‖ < 160 := by
    rw [norm_dilate]
    constructor <;> linarith [(middlePoint 0).2.1, (middlePoint 0).2.2]
  refine congrFun (comp_eq_of_eventually_eq (c := fun x : openAnnulus => g k x)
    (hg.isLocalDiffeomorph k) (hg.injective k) hφ' hJ hJ' (fun x => h x x.2) hφJ
    (x₀ := ⟨_, mem_annulus_of_norm (by norm_num) hz.1.le hz.2⟩) ?_) ⟨x, hx⟩
  have h1 : Continuous fun x : openAnnulus => ‖x.1.1‖ :=
    (continuous_subtype_val.comp continuous_subtype_val).norm
  filter_upwards [(isOpen_Ioo.preimage h1).mem_nhds hz] with y hy
  exact isotopyGroup_apply_eq hφ (.inl (hg.mem_collars k hy.1 hy.2))

/-- The annuli do not meet the discs and annuli among the components. -/
theorem AreAnnuli.not_isExceptional (hg : AreAnnuli Y s g) (k : κ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ annulus 1) : ¬ IsExceptional (g k x) := by
  have h := (isClopen_isExceptional (M := Y.carrier)).compl.preimage
    (hg.isLocalDiffeomorph k).contMDiff.continuous
  obtain ⟨R, ρ, o, e, hR, hρ, he, hYe, hg⟩ := hg
  obtain ⟨z, hz⟩ := middlePoint 0
  refine (h.eq_univ ⟨⟨_, dilate_halfTurn_mem (by norm_num) hz.1 hz.2.le⟩, ?_⟩).ge (mem_univ ⟨x, hx⟩)
  show ¬ IsExceptional (g k (dilate (halfTurn z)))
  rw [hg.eq_end k z hz.1 hz.2.le]
  exact he.not_isExceptional _ hz.1 (hz.2.trans hR)

open Classical in
theorem exists_isRelComplexFamily_fixedPart (hg : AreAnnuli Y s g) (J₁ : Y.Structures 0) :
    ∃ J₀ : ∀ x : Y.carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsRelComplexFamily (n := 0) (Y.J default) (Y.collars ∪ {x | IsExceptional x}) (fun _ => J₀) ∧
        ∀ k, ∀ x ∈ annulus 1, J₀ (g k x) = J₁.1 default (g k x) :=
  ⟨fun x => if IsExceptional x then Y.J default x else J₁.1 default x,
    (isRelComplexFamily_trim J₁).member default, fun k _ hx => if_neg (hg.not_isExceptional k hx)⟩

variable {J₀ : ∀ x : Y.carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  (h₀ : IsRelComplexFamily (n := 0) (Y.J default) (Y.collars ∪ {x | IsExceptional x}) fun _ => J₀)

/-- Structures that are fixed on the annuli as points of the Teichmüller space. -/
def toTeichmuller (g : κ → EuclideanHalfSpace 2 → Y.carrier) :
    markedStructures J₀ (fixedPart g) ⟶ Y.teichmuller :=
  relax (K' := fixedPart g) subset_union_left h₀ ≫ Y.markedToTeichmuller

theorem mono_toTeichmuller (hg : IsModel Y s g) : Mono (toTeichmuller h₀ g) := by
  have := Y.isIso_markedToTeichmuller
  have : Mono (relax (K' := fixedPart g) subset_union_left h₀) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun d => (mono_iff_injective _).2 ?_
    refine injective_relax _ h₀ (fun φ hφ J J' hJ hJ' hφJ => hg.mem_isotopyGroup φ hφ
      fun k x hx => hg.areAnnuli.apply_eq hφ hJ.isComplexFamily hJ'.isComplexFamily
        (fun y hy => ?_) hφJ hx) d
    have hy' : g k y ∈ fixedPart g := .inr (mem_iUnion.2 ⟨k, y, hy, rfl⟩)
    rw [hJ.eq_of_mem default _ hy', hJ'.eq_of_mem default _ hy']
  exact mono_comp _ _

theorem range_toTeichmuller (hg : IsModel Y s g) (hJ₀ : ∀ k, ∀ x ∈ annulus 1, ∀ v : Plane,
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
      J₀ (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v)) :
    SSet.Subcomplex.range (toTeichmuller h₀ g) = capped Y s := by
  classical
  refine Subfunctor.ext (funext fun d => Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | h J =>
    have hJ : IsRelComplexFamily J₀ (fixedPart g) (toFamily J) := J.2
    obtain ⟨R, ρ, o, e, hR, hρ, he, hYe, hg'⟩ := hg.areAnnuli
    refine ⟨ofMarked ⟨J.1, isRelComplexFamily_of_subset subset_union_left h₀ hJ⟩,
      ⟨R, ρ, o, e, g, hR, hρ, he, fun _ => hYe, hg', fun b k x hx v => ?_⟩, rfl⟩
    exact (hJ₀ k x hx v).trans (DFunLike.congr_fun (hJ.eq_of_mem b _
      (.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩))).symm _)
  · rintro ⟨J, ⟨R, ρ, o, e, h, hR, hρ, he, hYe, hh, hJh⟩, rfl⟩
    have b₀ : ExtendedSimplex d.unop.len := HigherBord.ExtSimplex.vertex 0
    obtain ⟨φ, hφ, hφg⟩ := hg.exists_mem h ⟨R, ρ, o, e, hR, hρ, he, hYe b₀, hh⟩
    have hψ := isSmoothIso_of_isSimplex (isSimplex_const (n := d.unop.len) ⟨φ, hφ⟩) default J
    -- the structure for which the model annuli are holomorphic
    have hJ' := isRelComplexFamily_trim (pullStructures hψ)
    have key (b k) {x} (hx : x ∈ annulus 1) : (pullStructures hψ).1 b (g k x) = J₀ (g k x) := by
      obtain ⟨R, ρ, o, e, hR, hρ, he, hYe, hg'⟩ := hg.areAnnuli
      have hgx := hg'.isLocalDiffeomorphAt k x ⟨hρ.trans hx.1, hx.2⟩
      have hev : (fun y => φ (g k y)) =ᶠ[𝓝 x] h k := by
        filter_upwards [(isOpen_annulus 1).mem_nhds hx] with y hy using hφg k y hy
      have hc : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (h k) x : Plane →L[ℝ] Plane) =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (g k x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x) :=
        hev.mfderiv_eq.symm.trans (mfderiv_comp x (hψ.isEmbeddingFamily.mdifferentiableAt b _)
          (hgx.mdifferentiableAt (by simp)))
      ext v : 1
      obtain ⟨w, rfl⟩ := (hgx.mfderivToContinuousLinearEquiv (by simp)).surjective v
      refine (hψ.isEmbeddingFamily.isInvertible_mfderiv b (g k x)).injective ?_
      have e1 : (J.1 b (φ (g k x)) : Plane →L[ℝ] Plane) = J.1 b (h k x) :=
        congrArg (β := Plane →L[ℝ] Plane) (fun y => J.1 b y) hev.eq_of_nhds
      refine (mfderiv_pullbackEnd hψ.isEmbeddingFamily b (g k x) _).trans ?_
      refine (DFunLike.congr_fun e1 _).trans ?_
      refine (congrArg (J.1 b (h k x)) (DFunLike.congr_fun hc w).symm).trans ?_
      refine (hJh b k x hx w).symm.trans ((DFunLike.congr_fun hc (planeI w)).trans ?_)
      exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (g k x)) (hJ₀ k x hx w)
    refine ⟨Quotient.mk _ ⟨fun x b => if IsExceptional x then Y.J default x else
      (pullStructures hψ).1 b x, isRelComplexFamily_union h₀ hJ' fun b x hx => ?_⟩, ?_⟩
    · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      exact (if_neg (hg.areAnnuli.not_isExceptional k hy)).trans (key b k hy)
    · refine Quotient.sound (s := Y.teichmullerSetoid _) ((Y.teichmullerSetoid _).trans
        (teichmullerSetoid_of_forall_eq (J' := pullStructures hψ) fun b x hx => if_neg hx)
        (teichmullerSetoid_of_isIso hφ (isIso_pullStructures hψ)))

theorem isOpen_fixedPart (hg : AreAnnuli Y s g) : IsOpen (fixedPart g) := by
  refine (Y.isOpen_collars.union isClopen_isExceptional.2).union (isOpen_iUnion fun k => ?_)
  have h := (hg.isLocalDiffeomorph k).isOpenMap.isOpen_range
  rwa [range_comp' (g k) Subtype.val, Subtype.range_coe] at h

/-- **Complex structures with annuli** at given ends are trivially fibrant up to isotopy, if there
are model annuli. -/
theorem IsModel.trivialFibrations_capped (hY : Y.IsThick) (hg : IsModel Y s g)
    (J₁ : Y.Structures 0)
    (hJ₁ : ∀ k, ∀ x ∈ annulus 1, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
      J₁.1 default (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v)) :
    SSet.trivialFibrations (toUnit (capped Y s : SSet.{0})) := by
  obtain ⟨J₀, h₀, h⟩ := exists_isRelComplexFamily_fixedPart hg.areAnnuli J₁
  have hJ₀ : IsComplexFamily (n := 0) fun _ => J₀ := h₀.isComplexFamily
  have h1 : SSet.trivialFibrations (toUnit (markedStructures J₀ (fixedPart g))) :=
    trivialFibrations_toUnit_markedStructures hJ₀ (isOpen_fixedPart hg.areAnnuli)
      (fun φ hφ J hJ hφJ => hY.eq_one_of_mem_isotopyGroup hJ.isComplexFamily
        (mem_isotopyGroup_of_subset subset_union_left hφ) hφJ)
      (trivialFibrations_toUnit_isotopyClass hg.hasExtensions)
  have := mono_toTeichmuller h₀ hg
  rw [← range_toTeichmuller h₀ hg fun k x hx v => (hJ₁ k x hx v).trans
    (DFunLike.congr_fun (h k x hx).symm _)]
  exact trivialFibrations_toUnit_of_trivialFibrations
    (show (MorphismProperty.monomorphisms SSet).rlp _ from
      MorphismProperty.of_isIso _ (SSet.Subcomplex.toRange (toTeichmuller h₀ g))) h1

end Annuli

end FurtherNotions.CircleCapping

/-
Automorphisms of flat bundles.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.FurtherProofs.BundleQuotient.CentralAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.FiniteStabilizer
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Centralizer
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Isomorphisms
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# Automorphisms of flat bundles

The automorphisms of the flat bundle of a representation are the elements of the complexification
that commute with it.  If only the centre of the compact group does, they are central, and the
stabiliser of the bundle in a universal family acts trivially on the parameters.

## Main results

* `UnitaryBundles.Cover.IsFrame.exists_center`: the automorphisms.
* `UnitaryBundles.Cover.IsFlatAt.hasTrivialStabilizer`: the stabiliser acts trivially.
* `UnitaryBundles.Cover.IsFlatAt.lieStabilizer_eq_bot`: there are no infinitesimal automorphisms.
* `UnitaryBundles.Cover.IsFlatAt.mem_centralLocus`: the converse.
-/

noncomputable section

open TensorProduct UpperHalfPlane RightComodule WithConv FlatConnection LaszloTheta BundleQuotient
open LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection QuantumRep.SUn Goldman
open HopfAlgebra (AffineTorsor IsComplexification IsCentralPoint extendPoint)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ShortProofs.GoodLocus (HasTrivialStabilizer)
open scoped MatrixGroups

/-- Central elements of a compact group are central in its complexification. -/
theorem HopfAlgebra.IsComplexification.isCentralPoint {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {K : Type*} [Group K] [TopologicalSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) {k : K} (hk : k ∈ Subgroup.center K) : IsCentralPoint (ι k) := by
  refine WithConv.ext (AlgHom.ext fun a => hι.injective (funext fun k' => ?_))
  have h1 : ∀ x y : WithConv (A →ₐ[ℂ] A), (ι k').ofConv ((x * y).ofConv a) =
      (toConv ((ι k').ofConv.comp x.ofConv) * toConv ((ι k').ofConv.comp y.ofConv)).ofConv a :=
    fun x y => DFunLike.congr_fun (AlgHom.comp_convMul_distrib (ι k').ofConv x y) a
  have h2 : extendPoint ℂ (ι k) = ι k := WithConv.ext (AlgHom.ext fun a => rfl)
  have h3 := Subgroup.mem_center_iff.1 hk k'
  simp only [h1, HopfAlgebra.comp_extendPoint, h2, AlgHom.comp_id, toConv_ofConv,
    ← map_mul, h3]

namespace UnitaryBundles

/-- The action of a central element on the points of a torsor. -/
theorem comp_centralHom {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [Algebra ℂ B]
    {P : AffineTorsor ℂ A B} {g : WithConv (A →ₐ[ℂ] ℂ)} (hg : IsCentralPoint g) (p : P →ₐ[ℂ] ℂ) :
    p.comp (P.centralHom hg).toAlgHom = translatePoint p g := by
  refine (P.isAlgebraCoaction.comp_act p _ _).trans ?_
  rw [HopfAlgebra.comp_extendPoint, AlgHom.comp_id]
  rfl

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K} {C : TwoChartCurve ℂ}
  {U : Cover j C} {T : TwoChartTorsor A C ℂ} {σ₀ : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ}
  {σ₁ : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ}

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Algebra.FiniteType ℂ A]

/-- If the centraliser of a representation is the centre, the automorphisms of its flat bundle are
central elements. -/
theorem Cover.IsFrame.exists_center (hj : IsProperCocompact j) (hι : IsComplexification ι)
    (hi : Function.Injective ι) (hc : Finite (Subgroup.center K)) (hρ : ρ ∈ centralLocus Γ K)
    (h : U.IsFrame ι ρ T (AlgHom.id ℂ ℂ) σ₀ σ₁) (e : TwoChartTorsor.Hom (AlgHom.id ℂ ℂ) T T) {n : ℕ}
    {c : Fin n → Fin n → A} :
    ∃ (k : K) (hk : k ∈ Subgroup.center K), ∀ x : T.P₀.rows c × T.P₁.rows c,
      e.mapPair x = (T.centralHom (hι.isCentralPoint hk)).mapPair x := by
  obtain ⟨g, h₀, h₁, hg⟩ := h.exists_forall_act_eq hj hι (h.comp e)
  have hρ' : ∀ k ∈ Subgroup.centralizer (Set.range ρ), k ∈ Subgroup.center K := fun k hk =>
    hρ k (MonoidHom.ext fun γ => mul_inv_eq_of_eq_mul (hk (ρ γ) ⟨γ, rfl⟩).symm)
  have : Finite (Subgroup.centralizer (Set.range ρ)) :=
    Finite.of_injective (Subgroup.inclusion hρ') (Subgroup.inclusion_injective _)
  obtain ⟨k, hk, rfl⟩ := hι.exists_eq_of_forall_mul_eq hi fun γ => (hg γ).symm
  have hk' := hι.isCentralPoint (hρ' k hk)
  have e₀ : e.hom₀ = (T.centralHom hk').hom₀ := h.isFlatFrame₀.hom_ext U.isChart₀.tensor fun z =>
    DFunLike.congr_fun ((h₀ z).symm.trans (comp_centralHom hk' (σ₀ z)).symm)
  have e₁ : e.hom₁ = (T.centralHom hk').hom₁ := h.isFlatFrame₁.hom_ext U.isChart₁.tensor fun z =>
    DFunLike.congr_fun ((h₁ z).symm.trans (comp_centralHom hk' (σ₁ z)).symm)
  exact ⟨k, hρ' k hk, fun x => Prod.ext (congrArg (fun f => AffineTorsor.Hom.mapRows f x.1) e₀)
    (congrArg (fun f => AffineTorsor.Hom.mapRows f x.2) e₁)⟩

section Points

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover j C} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {D : Setting C A}
  {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L]
  [HopfAlgebra ℂ L] {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
  {γ : Fin D.a → Fin D.a → L} {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction}
  {x y : B →ₐ[ℂ] ℂ}

/-- The translate of a point. -/
theorem comp_point_eq (hP : P.IsAlgebraCoaction) {S : Type*} [CommRing S] [Algebra ℂ S]
    (x : B →ₐ[ℂ] S) (s : L →ₐ[ℂ] ℂ) : x.comp (hP.point s) =
      (Algebra.TensorProduct.lift x ((Algebra.ofId ℂ S).comp s) fun _ _ => Commute.all _ _).comp
        hP.algHom := by
  refine AlgHom.ext fun b => ?_
  simp only [IsAlgebraCoaction.point, AlgHom.comp_apply]
  induction hP.algHom b using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b l => simp [Algebra.ofId_apply, Algebra.smul_def, mul_comm]

/-- An element of the stabiliser gives an automorphism of the member. -/
theorem exists_hom_of_comp_point_eq (hv : D.IsFrameAction T v γ hP) {s : L →ₐ[ℂ] ℂ}
    (hs : x.comp (hP.point s) = x) {T' : TwoChartTorsor A C ℂ} (h : TwoChartTorsor.Hom x T T') :
    ∃ e : TwoChartTorsor.Hom (AlgHom.id ℂ ℂ) T' T', ∀ j, e.mapPair (h.mapPair (v j)) =
      ∑ i, T'.baseSMul D.c (s (γ i j)) (h.mapPair (v i)) := by
  obtain ⟨h', hh'⟩ := hv ℂ x s T' h
  obtain ⟨e, he⟩ := h.exists_factor (χ := AlgHom.id ℂ ℂ) (χ' := x) rfl
    (h'.copy (hs.symm.trans (comp_point_eq hP x s)))
  exact ⟨e, fun j => (TwoChartTorsor.Hom.mapPair_comp h e _).symm.trans
    ((TwoChartTorsor.Hom.mapPair_congr he _).trans (hh' j))⟩

/-- The coefficients of a multiple of a member of a family of sections. -/
theorem sum_baseSMul_ite {R : Type} [CommRing R] [Algebra ℂ R] (T : TwoChartTorsor A C R) {a n : ℕ}
    {c : Fin n → Fin n → A} (w : Fin a → T.P₀.rows c × T.P₁.rows c) (r : R) (j : Fin a) :
    ∑ i, T.baseSMul c (if i = j then r else 0) (w i) = T.baseSMul c r (w j) := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [TwoChartTorsor.baseSMul, hij]) (by simp),
    if_pos rfl]

/-- A central element changes a frame by scalars. -/
theorem _root_.BundleQuotient.Setting.IsThetaFrame.mapPair_centralHom {R : Type} [CommRing R]
    [Algebra ℂ R] {T : TwoChartTorsor A C R} {l : Fin (D.r * D.e) → Fin D.r → ℂ}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hw : D.IsThetaFrame l T w)
    {g : WithConv (A →ₐ[ℂ] ℂ)} (hg : IsCentralPoint g) {c : ℕ → ℂ}
    (hc : ∀ i j, g.ofConv (D.c i j) = if i = j then c (D.block i) else 0) (j : Fin D.a) :
    (T.centralHom hg).mapPair (w j) =
      T.baseSMul D.c (algebraMap ℂ R (c (D.frameBlock j))) (w j) :=
  D.mapPair_centralHom T hg hc
    (D.component_eq_self_iff.2 ⟨hw.fst_eq_zero j, hw.snd_eq_zero j⟩)

end Points

section Surface

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ ρ' : RelatorGroup g →* K} {D : Setting C A}
  {l : Fin (D.r * D.e) → Fin D.r → ℂ} {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L]
  [HopfAlgebra ℂ L] {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
  {γ : Fin D.a → Fin D.a → L} {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction}
  {x y : B →ₐ[ℂ] ℂ}

/-- If the centraliser of a representation is the centre, the elements of the stabiliser of its flat
bundle act on frames as elements of the centre. -/
theorem Cover.IsFlatAt.exists_center (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hi : Function.Injective ι) (hc : Finite (Subgroup.center K))
    (hD : D.toBlockRepresentation.IsIrreducible) (hT : D.IsUniversal l T v)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) K) {s : L →ₐ[ℂ] ℂ} (hs : x.comp (hP.point s) = x) :
    ∃ k ∈ Subgroup.center K, ∃ c : ℕ → ℂ,
      (∀ i j, (ι k).ofConv (D.c i j) = if i = j then c (D.block i) else 0) ∧
        ∀ i j, s (γ i j) = if i = j then c (D.frameBlock j) else 0 := by
  obtain ⟨T', ⟨f⟩⟩ := T.exists_hom x
  obtain ⟨σ₀, σ₁, hσ⟩ := Cover.isFlatAt_iff_exists_isFrame.1
    ((Cover.isFlatAt_comp_iff f (AlgHom.id ℂ ℂ)).1 hx)
  obtain ⟨e, he⟩ := exists_hom_of_comp_point_eq hv hs f
  obtain ⟨k, hk, hek⟩ := hσ.exists_center (isProperCocompact_mirrorHom hg hh) hι hi hc hρ e
    (c := D.c)
  obtain ⟨c, hc⟩ := hD.exists_apply_eq (hι.isCentralPoint hk)
  have hw := hT.isThetaFrame.map f
  refine ⟨k, hk, c, hc, fun i j => congrFun ((T'.isFrame_iff.1 hw.isFrame).1
    (a₁ := fun i => s (γ i j)) (a₂ := fun i => if i = j then c (D.frameBlock j) else 0) ?_) i⟩
  refine (he j).symm.trans ((hek _).trans ((hw.mapPair_centralHom _ hc j).trans ?_))
  exact (sum_baseSMul_ite T' _ _ j).symm

/-- If the centraliser is the centre, the stabiliser acts trivially. -/
theorem Cover.IsFlatAt.hasTrivialStabilizer (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hi : Function.Injective ι) (hc : Finite (Subgroup.center K))
    (hD : D.toBlockRepresentation.IsIrreducible) (hT : D.IsUniversal l T v)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) K) : HasTrivialStabilizer hP x := by
  intro s hs
  obtain ⟨k, hk, c, hc, hs'⟩ := hx.exists_center hg hh hι hi hc hD hT hv hρ hs
  obtain ⟨f, hf⟩ := hv B (AlgHom.id ℂ B) ((Algebra.ofId ℂ B).comp s.hom) T
    (TwoChartTorsor.Hom.id T)
  have h1 := hT.algHom_ext f (T.centralHom (hι.isCentralPoint hk)) (funext fun j => by
    refine (hf j).trans (Eq.trans ?_ (hT.isThetaFrame.mapPair_centralHom _ hc j).symm)
    rw [← sum_baseSMul_ite]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AlgHom.comp_apply, hs', apply_ite (Algebra.ofId ℂ B), map_zero]
    rfl)
  rwa [← comp_point_eq, AlgHom.id_comp] at h1

/-- If the centraliser is the centre, there are no infinitesimal automorphisms. -/
theorem Cover.IsFlatAt.lieStabilizer_eq_bot (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hi : Function.Injective ι) (hc : Finite (Subgroup.center K))
    (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) K) : P.lieStabilizer x.toLinearMap = ⊥ := by
  obtain ⟨T', ⟨f⟩⟩ := T.exists_hom x
  obtain ⟨σ₀, σ₁, hσ⟩ := Cover.isFlatAt_iff_exists_isFrame.1
    ((Cover.isFlatAt_comp_iff f (AlgHom.id ℂ ℂ)).1 hx)
  refine hγ.lieStabilizer_eq_bot ?_
  have key : ∀ s ∈ {s : L →ₐ[ℂ] ℂ | ∀ b, s (P.orbitForm x.toLinearMap b) = x.toLinearMap b},
      ∃ k : Subgroup.center K, ∀ j, ∑ i, T'.baseSMul D.c (s (γ i j)) (f.mapPair (v i)) =
        (T'.centralHom (hι.isCentralPoint k.2)).mapPair (f.mapPair (v j)) := fun s hs => by
    obtain ⟨e, he⟩ := exists_hom_of_comp_point_eq hv (x := x) (s := s) (AlgHom.ext fun b => by
      rw [AlgHom.comp_apply, hP.point_apply]
      exact (P.apply_reynolds (μ := s.toLinearMap) x.toLinearMap b).trans (hs b)) f
    obtain ⟨k, hk, hek⟩ := hσ.exists_center (isProperCocompact_mirrorHom hg hh) hι hi hc hρ e
    exact ⟨⟨k, hk⟩, fun j => (he j).symm.trans (hek _)⟩
  choose k hk using key
  refine @Set.toFinite _ _ (Finite.of_injective (fun s => k s.1 s.2) fun s s' hss => ?_)
  refine Subtype.ext (hγ.algHom_ext fun i j => ?_)
  have hw := hT.isThetaFrame.map f
  exact congrFun ((T'.isFrame_iff.1 hw.isFrame).1 (a₁ := fun i => s.1 (γ i j))
    (a₂ := fun i => s'.1 (γ i j)) ((hk s.1 s.2 j).trans ((congrArg (fun k : Subgroup.center K =>
      (T'.centralHom (hι.isCentralPoint k.2)).mapPair (f.mapPair (v j))) hss).trans
        (hk s'.1 s'.2 j).symm))) i

/-- Conversely, in a family where some centraliser is the centre. -/
theorem Cover.IsFlatAt.mem_centralLocus (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hi : Function.Injective ι) (hc : Finite (Subgroup.center K))
    (hD : D.toBlockRepresentation.IsIrreducible) (hT : D.IsUniversal l T v)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hv : D.IsFrameAction T v γ hP)
    (hx : U.IsFlatAt ι ρ T x) (hρ : ρ ∈ centralLocus (RelatorGroup g) K)
    (hy : U.IsFlatAt ι ρ' T y) (hs : HasTrivialStabilizer hP y) :
    ρ' ∈ centralLocus (RelatorGroup g) K := by
  intro k hk
  obtain ⟨T', ⟨f⟩⟩ := T.exists_hom y
  obtain ⟨σ₀, σ₁, hσ⟩ := Cover.isFlatAt_iff_exists_isFrame.1
    ((Cover.isFlatAt_comp_iff f (AlgHom.id ℂ ℂ)).1 hy)
  have hσ' := hσ.conj k
  rw [hk] at hσ'
  -- the automorphism `e` of the bundle that belongs to `k`
  obtain ⟨e, he₀, he₁⟩ := hσ'.exists_hom hσ
  have hw := hT.isThetaFrame.map f
  have hw' := hw.map e
  obtain ⟨M, hM, hMb, hMw⟩ := D.exists_isUnit_matrix (β := D.frameBlock) hw.isFrame hw'.isFrame
    (fun j => D.component_eq_self_iff.2 ⟨hw.fst_eq_zero j, hw.snd_eq_zero j⟩)
    fun j => D.component_eq_self_iff.2 ⟨hw'.fst_eq_zero j, hw'.snd_eq_zero j⟩
  obtain ⟨s, hs', -⟩ := hγ.existsUnique ℂ M hM hMb
  have hys : y.comp (hP.point s) = y := by
    obtain ⟨f', hf'⟩ := hv ℂ y s T' f
    refine (comp_point_eq hP y s).trans (hT.algHom_ext f' (e.comp f) (funext fun j => ?_))
    refine (hf' j).trans (Eq.trans ?_ (TwoChartTorsor.Hom.mapPair_comp f e _).symm)
    simp only [hs']
    exact hMw j
  have hs1 : hP.point s = AlgHom.id ℂ B := hs ⟨s⟩ hys
  -- it is a central element `k'`
  obtain ⟨k', hk', c, hc', hsc⟩ := hx.exists_center hg hh hι hi hc hD hT hv hρ (s := s) (by
    rw [hs1, AlgHom.comp_id])
  have hk'' := hι.isCentralPoint hk'
  have hek : e = T'.centralHom hk'' := by
    refine e.eq_of_mapPair_eq D.isComatrix D.adjoin_eq_top
      (TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hw.surjective_cech hw.isFrame) _
      fun j => (hMw j).symm.trans (Eq.trans ?_ (hw.mapPair_centralHom hk'' hc' j).symm)
    rw [← sum_baseSMul_ite]
    simp only [← hs', hsc]
    rfl
  subst hek
  have hkk : ι k⁻¹ = ι k' := by
    by_cases hI : I ∈ U.D₀
    · let z : {z // z ∉ U.D₁} := ⟨I, U.disjoint.notMem_of_mem_left hI⟩
      exact eq_of_translatePoint_eq ((AlgHom.ext fun x => (he₁ z x).symm).trans
        (comp_centralHom hk'' (σ₁ z)))
    · exact eq_of_translatePoint_eq ((AlgHom.ext fun x => (he₀ ⟨I, hI⟩ x).symm).trans
        (comp_centralHom hk'' (σ₀ ⟨I, hI⟩)))
  exact inv_mem_iff.1 (hi hkk ▸ hk')

end Surface

end UnitaryBundles

/-
Flat bundles near a member of a universal family.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaLocus
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Family
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Isomorphisms

/-!
# Smooth lifts of flat bundles

If the flat bundle of a representation is a member of a universal family of torsors with frames,
then so are those of the representations nearby, for points of the parameters that depend smoothly
on the representation: the frame of the member extends to the family of all flat bundles near the
representation.

## Main results

* `UnitaryBundles.exists_isFlatNear`
-/

noncomputable section

open Filter Topology TensorProduct UpperHalfPlane LowDimensionalTopology.TwistedHodge FlatConnection
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open BundleQuotient (Setting)
open BundleQuotient.Setting (exists_isUnit_matrix)
open QuantumRep.SUn FurtherProofs.LaszloSection
open scoped ContDiff MatrixGroups

universe u

/-- A frame of a member of a family with values in the field extends to a frame of the family if the
family has any. -/
theorem BundleQuotient.Setting.IsThetaFrame.exists_map_eq {k H R : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] {C : TwoChartCurve k} {D : Setting C H}
    {l : Fin (D.r * D.e) → Fin D.r → k} {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C k}
    {f : R →ₐ[k] k} (h : TwoChartTorsor.Hom f T T₀) {v} (hv : D.IsThetaFrame l T v) {w}
    (hw : D.IsThetaFrame l T₀ w) : ∃ v', D.IsThetaFrame l T v' ∧ ∀ j, h.mapPair (v' j) = w j := by
  have hβ {S : Type u} [CommRing S] [Algebra k S] {T : TwoChartTorsor H C S} {v}
      (hv : D.IsThetaFrame l T v) (i) : D.component T (D.frameBlock i) (v i) = v i :=
    D.component_eq_self_iff.2 ⟨hv.fst_eq_zero i, hv.snd_eq_zero i⟩
  obtain ⟨M, hM, hMβ, hMw⟩ := exists_isUnit_matrix (hv.map h).isFrame hw.isFrame (hβ (hv.map h))
    (hβ hw)
  refine ⟨fun j => ∑ i, T.baseSMul D.c (algebraMap k R (M i j)) (v i), ?_, fun j => ?_⟩
  · have hM' : IsUnit (M.transpose.map (algebraMap k R)) :=
      ((Matrix.isUnit_transpose M).2 hM).map (algebraMap k R).mapMatrix
    refine hv.of_isFrame (hv.isFrame.changeFrame hM'.unit) fun j => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.component_baseSMul]
    rcases eq_or_ne (D.frameBlock i) (D.frameBlock j) with e | e
    · rw [← e, hβ hv]
    · simp [hMβ i j e, TwoChartTorsor.baseSMul, Prod.mk_zero_zero]
  · rw [map_sum, ← hMw j]
    exact Finset.sum_congr rfl fun i _ => by
      rw [h.mapPair_baseSMul, f.commutes, Algebra.algebraMap_self_apply]
      rfl

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ₀ : Γ →* K}

/-! ### Representations where a function does not vanish -/

section Freeze

variable {s : smoothAt ι ρ₀} (hs : s.1 ρ₀ ≠ 0)

open Classical in
variable (s) in
/-- The representation, or `ρ₀` where the function `s` vanishes. -/
def freeze (ρ : Γ →* K) : Γ →* K :=
  if s.1 ρ = 0 then ρ₀ else ρ

/-- Where the function does not vanish nothing changes. -/
theorem freeze_of_ne {ρ : Γ →* K} (h : s.1 ρ ≠ 0) : freeze s ρ = ρ :=
  if_neg h

include hs in
/-- The function vanishes nowhere afterwards. -/
theorem apply_freeze_ne (ρ : Γ →* K) : s.1 (freeze s ρ) ≠ 0 := by
  by_cases h : s.1 ρ = 0
  · rwa [freeze, if_pos h]
  · rwa [freeze_of_ne h]

include hs in
/-- Near `ρ₀` nothing changes. -/
theorem exists_eventually_freeze_eq : ∃ S, ∀ S', S ⊆ S' →
    ∀ᶠ ρ in comap (coefficients ι S') (𝓝 (coefficients ι S' ρ₀)), freeze s ρ = ρ := by
  obtain ⟨S, hS⟩ := s.2
  refine ⟨S, fun S' h => ?_⟩
  obtain ⟨F, hF, e⟩ := IsSmoothIn.of_comp (c := coefficients ι S') (contDiff_restrict h) hS
  have h0 : F (coefficients ι S' ρ₀) ≠ 0 := (eventually_comap.1 e).self_of_nhds ρ₀ rfl ▸ hs
  filter_upwards [e, tendsto_comap.eventually (hF.continuousAt.eventually_ne h0)] with ρ h1 h2
  exact freeze_of_ne (h1 ▸ h2)

/-- Functions of the representation where `s` does not vanish. -/
def freezeHom : smoothAt ι ρ₀ →ₐ[ℂ] smoothAt ι ρ₀ where
  toFun f := ⟨f.1 ∘ freeze s, by
    classical
    obtain ⟨S, hS⟩ := f.2
    obtain ⟨S', hS'⟩ := exists_eventually_freeze_eq hs
    refine ⟨S ∪ S', IsSmoothIn.comp (c := coefficients ι S)
      (contDiff_restrict Finset.subset_union_left).contDiffAt
      ((hS' _ Finset.subset_union_right).mono fun ρ h => ?_) (by rwa [freeze_of_ne hs])⟩
    rw [h]
    rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Families of functions where `s` does not vanish. -/
def freezeFamilies (D : Set ℍ) : smoothFamilies ι ρ₀ D →ₐ[ℂ] smoothFamilies ι ρ₀ D where
  toFun F := ⟨fun p => F.1 (freeze s p.1, p.2), fun z => by
    classical
    obtain ⟨S, hS⟩ := F.2.1 z
    obtain ⟨S', hS'⟩ := exists_eventually_freeze_eq hs
    have h1 : Tendsto Prod.fst (comap (pointCoefficients ι D (S ∪ S')) (𝓝 (_, z.1)))
        (comap (coefficients ι (S ∪ S')) (𝓝 (coefficients ι (S ∪ S') ρ₀))) :=
      tendsto_comap_iff.2 ((continuous_fst.tendsto _).comp tendsto_comap)
    refine ⟨S ∪ S', IsSmoothIn.comp (c := pointCoefficients ι D S) (x' := (ρ₀, z))
      (π := fun p : (Γ →* K) × {z // z ∉ D} => (freeze s p.1, p.2))
      ((contDiff_restrict Finset.subset_union_left).prodMap contDiff_id).contDiffAt
      ((h1.eventually (hS' _ Finset.subset_union_right)).mono fun p h => ?_)
      (by rwa [freeze_of_ne hs])⟩
    rw [h]
    rfl, by
    obtain ⟨n, hn⟩ := F.2.2
    exact ⟨n, fun ρ => hn (freeze s ρ)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The function is invertible afterwards. -/
theorem isUnit_freezeHom : IsUnit (freezeHom hs s) := by
  obtain ⟨S, F, hF, e⟩ := (freezeHom hs s).2
  have h0 : F (coefficients ι S ρ₀) ≠ 0 :=
    (eventually_comap.1 e).self_of_nhds ρ₀ rfl ▸ apply_freeze_ne hs ρ₀
  refine IsUnit.of_mul_eq_one ⟨fun ρ => (s.1 (freeze s ρ))⁻¹, S, fun c => (F c)⁻¹, hF.inv h0,
    e.mono fun ρ h => congrArg (·⁻¹) h⟩ (Subtype.ext (funext fun ρ => ?_))
  exact mul_inv_cancel₀ (apply_freeze_ne hs ρ)

/-! ### Frames over a chart -/

variable {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}
  {P Q : AffineTorsor ℂ A (smoothAt ι ρ₀ ⊗[ℂ] E)}

/-- The point of a chart at a representation where nothing changes. -/
theorem lift_comp_map_freezeHom (v : E →ₐ[ℂ] ℂ) (ρ : Γ →* K) :
    (Algebra.TensorProduct.lift (evalAt ι ρ₀ ρ) v fun _ _ => .all _ _).comp
      (Algebra.TensorProduct.map (freezeHom hs) (AlgHom.id ℂ E)) =
        Algebra.TensorProduct.lift (evalAt ι ρ₀ (freeze s ρ)) v fun _ _ => .all _ _ :=
  Algebra.TensorProduct.ext' fun f a => by
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul]
    rfl

/-- The frame after a change of the family where `s` vanishes. -/
theorem exists_freezeFrame (hv : IsChart j D v) {σ : P →ₐ[ℂ] smoothFamilies ι ρ₀ D}
    (hσ : ∀ ρ, s.1 ρ ≠ 0 → IsFlatFrame j ι ρ
      (fun z => Algebra.TensorProduct.lift (evalAt ι ρ₀ ρ) (v z) fun _ _ => .all _ _) P
        fun z => (familyEval ι ρ₀ D ρ z).comp σ)
    (k : AffineTorsor.Hom (Algebra.TensorProduct.map (freezeHom hs) (AlgHom.id ℂ E)) P Q) :
    ∃ τ : Q →ₐ[ℂ] smoothFamilies ι ρ₀ D, (∀ x, τ (k.toAlgHom x) = freezeFamilies hs D (σ x)) ∧
      (∀ b, τ (algebraMap _ Q b) = baseFamilies ι ρ₀ hv b) ∧ ∀ ρ, s.1 ρ ≠ 0 → IsFlatFrame j ι ρ
        (fun z => Algebra.TensorProduct.lift (evalAt ι ρ₀ ρ) (v z) fun _ _ => .all _ _) Q
          fun z => (familyEval ι ρ₀ D ρ z).comp τ := by
  have h0 (b) : freezeFamilies hs D (σ (algebraMap _ P b)) = baseFamilies ι ρ₀ hv
      (Algebra.TensorProduct.map (freezeHom hs) (AlgHom.id ℂ E) b) := Subtype.ext (funext fun p =>
    ((hσ _ (apply_freeze_ne hs p.1)).apply_algebraMap p.2 b).trans <|
      (DFunLike.congr_fun (lift_comp_map_freezeHom hs (v p.2) p.1) b).symm.trans
        (familyEval_baseFamilies ι ρ₀ hv p.1 p.2 _).symm)
  obtain ⟨τ, ⟨h1, h2⟩, -⟩ := k.existsUnique_algHom ((freezeFamilies hs D).comp σ)
    (baseFamilies ι ρ₀ hv) h0
  refine ⟨τ, DFunLike.congr_fun h1, DFunLike.congr_fun h2, fun ρ hρ => ?_⟩
  obtain ⟨τ', hτ', h3⟩ := IsFlatFrame.exists_comp_eq (j := j) (ι := ι) (ρ := ρ)
    (v := fun z => Algebra.TensorProduct.lift (evalAt ι ρ₀ ρ) (v z) fun _ _ => .all _ _)
    (σ := fun z => (familyEval ι ρ₀ D ρ z).comp σ) (by
      simp only [lift_comp_map_freezeHom, freeze_of_ne hρ]
      exact hσ ρ hρ) k (hv.exists_hasPoles_lift _) fun γ z z' hz => by rw [hv.apply_smul γ z z' hz]
  convert hτ' using 2 with z
  refine k.algHom_ext (fun x => ?_) fun b => ?_
  · refine Eq.trans ?_ (DFunLike.congr_fun (h3 z) x).symm
    refine (congrArg (familyEval ι ρ₀ D ρ z) (DFunLike.congr_fun h1 x)).trans ?_
    exact congrArg (fun ρ => (σ x).1 (ρ, z)) (freeze_of_ne hρ)
  · refine (congrArg (familyEval ι ρ₀ D ρ z) (DFunLike.congr_fun h2 b)).trans ?_
    exact (familyEval_baseFamilies ι ρ₀ hv ρ z b).trans (hτ'.apply_algebraMap z b).symm

end Freeze

variable {C : TwoChartCurve ℂ} {U : Cover j C} {R R' : Type} [CommRing R] [Algebra ℂ R]
  [CommRing R'] [Algebra ℂ R'] {ψ : R →ₐ[ℂ] R'} {T : TwoChartTorsor A C R}
  {T' : TwoChartTorsor A C R'}

/-- A smooth family of flat bundles gives one for each family that maps to it. -/
theorem Cover.IsFlatNear.comp {χ : (Γ →* K) → R' →ₐ[ℂ] ℂ} (hT : U.IsFlatNear ι ρ₀ T' χ)
    (f : TwoChartTorsor.Hom ψ T T') : U.IsFlatNear ι ρ₀ T fun ρ => (χ ρ).comp ψ := by
  have key : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (χ : R' →ₐ[ℂ] ℂ) (v : B →ₐ[ℂ] ℂ),
      Algebra.TensorProduct.lift (χ.comp ψ) v (fun _ _ => .all _ _) =
        (Algebra.TensorProduct.lift χ v fun _ _ => .all _ _).comp
          (Algebra.TensorProduct.map ψ (AlgHom.id ℂ B)) := fun χ v =>
    Algebra.TensorProduct.ext' fun a b => by simp
  obtain ⟨σ₀, σ₁, σ, s, hs, h⟩ := hT
  refine ⟨σ₀.comp f.map₀, σ₁.comp f.map₁, σ.comp f.map, s, hs, fun ρ hρ => ?_⟩
  obtain ⟨h₀, h₁, h, hc₀, hc₁⟩ := h ρ hρ
  simp only [key]
  refine ⟨h₀.comp f.hom₀, h₁.comp f.hom₁, h.comp f.homOverlap, fun z x => ?_, fun z x => ?_⟩
  · exact (congrArg (fun y => (σ y).1 (ρ, z)) (DFunLike.congr_fun f.comm₀ x)).trans (hc₀ z _)
  · exact (congrArg (fun y => (σ y).1 (ρ, z)) (DFunLike.congr_fun f.comm₁ x)).trans (hc₁ z _)

/-- **The family of flat bundles changed where a function vanishes** is one near `ρ₀`. -/
theorem Cover.IsFlatNear.exists_freeze {T : TwoChartTorsor A C (smoothAt ι ρ₀)}
    (hT : U.IsFlatNear ι ρ₀ T (evalAt ι ρ₀)) : ∃ s : smoothAt ι ρ₀, s.1 ρ₀ ≠ 0 ∧
      ∀ (s' : smoothAt ι ρ₀) (h : (s * s').1 ρ₀ ≠ 0) (T' : TwoChartTorsor A C (smoothAt ι ρ₀)),
        TwoChartTorsor.Hom (freezeHom h) T T' → U.IsFlatNear ι ρ₀ T' (evalAt ι ρ₀) := by
  obtain ⟨σ₀, σ₁, σ, s, hs, h⟩ := hT
  refine ⟨s, hs, fun s' h' T' k => ?_⟩
  have hne {ρ} (hρ : (s * s').1 ρ ≠ 0) : s.1 ρ ≠ 0 := left_ne_zero_of_mul hρ
  obtain ⟨τ₀, e₀, b₀, h₀⟩ := exists_freezeFrame h' U.isChart₀ (fun ρ hρ => (h ρ (hne hρ)).1) k.hom₀
  obtain ⟨τ₁, e₁, b₁, h₁⟩ :=
    exists_freezeFrame h' U.isChart₁ (fun ρ hρ => (h ρ (hne hρ)).2.1) k.hom₁
  obtain ⟨τ, e, b, h₂⟩ :=
    exists_freezeFrame h' U.isChart (fun ρ hρ => (h ρ (hne hρ)).2.2.1) k.homOverlap
  let r₀ := restrictFamilies ι ρ₀ (Set.subset_union_left (s := U.D₀) (t := U.D₁))
  let r₁ := restrictFamilies ι ρ₀ (Set.subset_union_right (s := U.D₀) (t := U.D₁))
  have hc₀ : τ.comp T'.ι₀.toAlgHom = r₀.comp τ₀ := by
    refine k.hom₀.algHom_ext (fun x => ?_) fun c => ?_
    · refine (congrArg τ (DFunLike.congr_fun k.comm₀ x)).symm.trans ((e _).trans ?_)
      refine Eq.trans (Subtype.ext (funext fun p => ?_)) (congrArg r₀ (e₀ x)).symm
      exact (h _ (hne (apply_freeze_ne h' p.1))).2.2.2.1 p.2 x
    · refine (congrArg τ (T'.ι₀.map_algebraMap c)).trans ((b _).trans ?_)
      refine Eq.trans ?_ (congrArg r₀ (b₀ c)).symm
      exact (restrictFamilies_baseFamilies _ _ _ (fun f a => by simp) U.apply_i₀ c).symm
  have hc₁ : τ.comp T'.ι₁.toAlgHom = r₁.comp τ₁ := by
    refine k.hom₁.algHom_ext (fun x => ?_) fun c => ?_
    · refine (congrArg τ (DFunLike.congr_fun k.comm₁ x)).symm.trans ((e _).trans ?_)
      refine Eq.trans (Subtype.ext (funext fun p => ?_)) (congrArg r₁ (e₁ x)).symm
      exact (h _ (hne (apply_freeze_ne h' p.1))).2.2.2.2 p.2 x
    · refine (congrArg τ (T'.ι₁.map_algebraMap c)).trans ((b _).trans ?_)
      refine Eq.trans ?_ (congrArg r₁ (b₁ c)).symm
      exact (restrictFamilies_baseFamilies _ _ _ (fun f a => by simp) U.apply_i₁ c).symm
  exact ⟨τ₀, τ₁, τ, s * s', h', fun ρ hρ => ⟨h₀ ρ hρ, h₁ ρ hρ, h₂ ρ hρ,
    fun z x => congrFun (congrArg Subtype.val (DFunLike.congr_fun hc₀ x)) (ρ, z),
    fun z x => congrFun (congrArg Subtype.val (DFunLike.congr_fun hc₁ x)) (ρ, z)⟩⟩

/-- **Smooth lifts** of the flat bundles to the universal family. -/
theorem exists_isFlatNear {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {U : Cover (mirrorHom h) C} {D : Setting C A}
    {l : Fin (D.r * D.e) → Fin D.r → ℂ} {ρ : RelatorGroup g →* K} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hι : HopfAlgebra.IsComplexification ι) {B : Type} [CommRing B]
    [Algebra ℂ B] {V : TwoChartTorsor A C B} {v} (hV : D.IsUniversal l V v) {x : B →ₐ[ℂ] ℂ}
    (hx : U.IsFlatAt ι ρ V x) : ∃ b, b ρ = x ∧ U.IsFlatNear ι ρ V b := by
  obtain ⟨T, hT⟩ := exists_family hg hh U hι ρ
  obtain ⟨T₀, ⟨k₀⟩⟩ := T.exists_hom (evalAt ι ρ ρ)
  obtain ⟨s, hs, hfreeze⟩ := hT.exists_freeze
  obtain ⟨s', hs', hflat⟩ := hT.exists_isFlatAt
  obtain ⟨h₀⟩ := hx.nonempty_hom ((Cover.isFlatAt_comp_iff k₀ (AlgHom.id ℂ ℂ)).1 (hflat ρ hs'))
  have hw := hV.isThetaFrame.map h₀
  obtain ⟨e, he, hlocus⟩ := hw.exists_locus k₀
  have hse : (s * e).1 ρ ≠ 0 := mul_ne_zero hs he
  obtain ⟨T', ⟨k⟩⟩ := T.exists_hom (freezeHom hse)
  obtain ⟨w, hw'⟩ := hlocus _ (freezeHom hse) T' k
    (isUnit_of_mul_isUnit_right (map_mul (freezeHom hse) s e ▸ isUnit_freezeHom hse))
  obtain ⟨k₁, -⟩ := k.existsUnique_factor (χ := evalAt ι ρ ρ)
    (fun f => congrArg f.1 (freeze_of_ne hse).symm) k₀
  obtain ⟨w', hw', hk⟩ := hw'.exists_map_eq k₁ hw
  obtain ⟨ψ, ⟨f, hf⟩, -⟩ := hV.existsUnique _ T' w' hw'
  refine ⟨fun ρ' => (evalAt ι ρ ρ').comp ψ, ?_, (hfreeze e hse T' k).comp f⟩
  exact (hV.existsUnique _ T₀ _ hw).unique ⟨k₁.comp f, fun j =>
    (TwoChartTorsor.Hom.mapPair_comp f k₁ _).trans ((congrArg _ (hf j)).trans (hk j))⟩
      ⟨h₀, fun j => rfl⟩

end UnitaryBundles

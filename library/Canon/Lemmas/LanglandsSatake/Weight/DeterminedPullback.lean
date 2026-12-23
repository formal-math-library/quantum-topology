import Canon.Lemmas.SatakeCategory.SmoothPullbackSubobject
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage

/-!
# Flat inverse images of modules determined on an open subset

Let `M` be quasi-coherent with the sections over each open `V` those over `V ⊓ O`, as for a direct
image from the retrocompact open `O`. On an affine open compatible families `g^L`-times a section,
for the functions `g` whose loci cover the trace of `O`, come from one section, and a flat base
change keeps this exactness. So along a flat morphism the inverse image has its sections
determined on the preimage of `O`.

## Main results

* `LanglandsSatake.bijective_restriction_transferPullback`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands Opposite TopologicalSpace
open scoped TensorProduct

namespace LanglandsSatake

/-- A flat base change keeps the exactness at the compatible families of finitely many
scalars. -/
theorem exists_smul_eq_of_isBaseChange {R B M N : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] {l : M →ₗ[R] N} (hl : IsBaseChange B l) {ι : Type*} [Fintype ι]
    (a : ι → R) (ha : ∀ m : ι → M, (∀ i j, a i • m j = a j • m i) → ∃ m₀, ∀ i, a i • m₀ = m i)
    (x : ι → N) (hx : ∀ i j, a i • x j = a j • x i) : ∃ n, ∀ i, a i • n = x i := by
  classical
  let μ : M →ₗ[R] ι → M := LinearMap.pi fun i => a i • LinearMap.id
  let κ : (ι → M) →ₗ[R] ι × ι → M :=
    LinearMap.pi fun p => a p.1 • LinearMap.proj p.2 - a p.2 • LinearMap.proj p.1
  have hex : Function.Exact μ κ := fun m => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨m₀, hm₀⟩ := ha m fun i j => sub_eq_zero.1 (congrFun h (i, j))
      exact ⟨m₀, funext hm₀⟩
    · rintro ⟨m₀, rfl⟩
      exact funext fun p => sub_eq_zero.2 (smul_comm (a p.1) (a p.2) m₀)
  let T := TensorProduct.piRight R R B fun _ : ι => M
  let T₂ := TensorProduct.piRight R R B fun _ : ι × ι => M
  have hμ : ∀ w i, T (μ.lTensor B w) i = a i • w := fun w i => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => simp [T, μ, TensorProduct.piRight_apply]
    | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq, smul_add]
  have hκ : ∀ w p, T₂ (κ.lTensor B w) p = a p.1 • T w p.2 - a p.2 • T w p.1 := fun w p => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => simp [T, T₂, κ, TensorProduct.piRight_apply, TensorProduct.tmul_sub]
    | add u v hu hv =>
      simp only [map_add, Pi.add_apply, hu, hv, smul_add]
      abel
  let E := hl.equiv.restrictScalars R
  let z : ι → B ⊗[R] M := fun i => E.symm (x i)
  have hz : κ.lTensor B (T.symm z) = 0 := T₂.injective <| funext fun p => by
    rw [hκ, T.apply_symm_apply, map_zero, Pi.zero_apply, sub_eq_zero]
    exact (map_smul E.symm _ _).symm.trans ((congrArg E.symm (hx p.1 p.2)).trans (map_smul _ _ _))
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact B hex _).1 hz
  refine ⟨E w, fun i => ?_⟩
  rw [← map_smul, ← hμ w i, hw, T.apply_symm_apply, E.apply_symm_apply]

/-- A compatible family of multiples, on an affine open, of a section over the trace of an open
comes from one section, when the sections over the trace are those of the affine open. -/
theorem exists_smul_eq_of_bijective_res {X : Scheme.{u}} {M : X.Modules} {V O : X.Opens}
    (hbij : Function.Bijective (M.res (inf_le_left : V ⊓ O ≤ V))) {ι : Type*} (g : ι → Γ(X, V))
    (hg : ∀ i, X.basicOpen (g i) ≤ O) (hcov : (V ⊓ O : X.Opens) ≤ ⨆ i, X.basicOpen (g i))
    (L : ℕ) (m : ι → Γ(M, V)) (hm : ∀ i j, g i ^ L • m j = g j ^ L • m i) :
    ∃ m₀ : Γ(M, V), ∀ i, g i ^ L • m₀ = m i := by
  let D : ι → X.Opens := fun i => X.basicOpen (g i)
  have hDV : ∀ i, D i ≤ V := fun i => X.basicOpen_le _
  have hD : ∀ i, D i ≤ V ⊓ O := fun i => le_inf (hDV i) (hg i)
  have hu : ∀ i, IsUnit (X.presheaf.map (homOfLE (hDV i)).op (g i ^ L)) := fun i => by
    rw [map_pow]
    exact (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (g i)).pow L
  let y : ∀ i, Γ(M, D i) := fun i => (↑(hu i).unit⁻¹ : Γ(X, D i)) • M.res (hDV i) (m i)
  have hy : ∀ i, X.presheaf.map (homOfLE (hDV i)).op (g i ^ L) • y i = M.res (hDV i) (m i) :=
    fun i => by rw [← mul_smul, IsUnit.mul_val_inv, one_smul]
  clear_value y
  have hy' : ∀ {W : X.Opens} i (h : W ≤ D i),
      X.presheaf.map (homOfLE (h.trans (hDV i))).op (g i ^ L) • M.res h (y i) =
        M.res (h.trans (hDV i)) (m i) := fun {W} i h => by
    refine Eq.trans ?_ ((congrArg (M.res h) (hy i)).trans (Scheme.Modules.res_res _ _ _))
    rw [Scheme.Modules.res_smul]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hunit : ∀ {W : X.Opens} i (h : W ≤ D i),
      IsUnit (X.presheaf.map (homOfLE (h.trans (hDV i))).op (g i ^ L)) := fun {W} i h => by
    have := (hu i).map (X.presheaf.map (homOfLE h).op).hom
    simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      using this
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ D (V ⊓ O)
    (fun i => homOfLE (hD i)) hcov y fun i j => by
      change M.res inf_le_left (y i) = M.res inf_le_right (y j)
      let W := D i ⊓ D j
      let r : Γ(X, V) → Γ(X, W) := X.presheaf.map (homOfLE (inf_le_left.trans (hDV i) : W ≤ V)).op
      have hb : IsUnit (r (g j ^ L)) := hunit j inf_le_right
      refine ((hunit i inf_le_left).mul hb).smul_left_cancel.1 ?_
      rw [mul_comm, mul_smul, hy' i inf_le_left, mul_comm, mul_smul, hy' j inf_le_right,
        ← Scheme.Modules.res_smul, ← Scheme.Modules.res_smul, hm i j]
  obtain ⟨m₀, hm₀⟩ := hbij.2 z
  refine ⟨m₀, fun i => hbij.1 ?_⟩
  rw [Scheme.Modules.res_smul, hm₀]
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ D (V ⊓ O) (fun j => homOfLE (hD j)) hcov
    _ _ fun j => ?_
  change M.res (hD j) _ = M.res (hD j) (M.res inf_le_left (m i))
  rw [Scheme.Modules.res_smul, Scheme.Modules.res_res, show M.res (hD j) z = y j from hz j]
  refine (hu j).smul_left_cancel.1 ?_
  rw [smul_comm, hy j]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  rw [← Scheme.Modules.res_smul, ← Scheme.Modules.res_smul, hm i j]

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  (f : X ⟶ Y) [Flat f.left] {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {O : Y.left.Opens}

/-- On an affine open over an affine open a section of the inverse image over the preimage of `O`
extends. -/
theorem exists_extension_transferPullback (hM : isQuasicoherentDModule Y M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) (hVO : IsCompact ((V ⊓ O : Y.left.Opens) : Set Y.left))
    (hbij : Function.Bijective (restrictDSection M (inf_le_left : V ⊓ O ≤ V)))
    {A : X.left.Opens} (hA : IsAffineOpen A) (hAV : A ≤ f.left ⁻¹ᵁ V)
    (s : DSections (transferPullback f M) (A ⊓ f.left ⁻¹ᵁ O)) :
    ∃ t, restrictDSection (transferPullback f M) (inf_le_left : A ⊓ f.left ⁻¹ᵁ O ≤ A) t = s := by
  classical
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  have : ((forgetAction X).obj (transferPullback f M)).IsQuasicoherent :=
    isQuasicoherent_transferPullback f M hM
  let N := (forgetAction X).obj (transferPullback f M)
  let M' := (forgetAction Y).obj M
  obtain ⟨F, hF⟩ : ∃ F : Finset {g : Γ(Y.left, V) // Y.left.basicOpen g ≤ O},
      ((V ⊓ O : Y.left.Opens) : Set Y.left) ⊆ ⋃ g ∈ F, (Y.left.basicOpen g.1 : Set Y.left) := by
    refine hVO.elim_finite_subcover _ (fun g => (Y.left.basicOpen g.1).2) fun x hx => ?_
    obtain ⟨g, hg, hxg⟩ := hV.exists_basicOpen_le ⟨x, hx.2⟩ hx.1
    exact Set.mem_iUnion.2 ⟨⟨g, hg⟩, hxg⟩
  let φ : Γ(Y.left, V) →+* Γ(X.left, A) := (f.left.appLE V A hAV).hom
  let W := A ⊓ f.left ⁻¹ᵁ O
  let E : F → X.left.Opens := fun g => X.left.basicOpen (φ g.1.1)
  have hEeq : ∀ g : F, E g = A ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g.1.1 := fun g =>
    Scheme.basicOpen_appLE _ _ _ _ _
  have hEW : ∀ g : F, E g ≤ W := fun g => by
    rw [hEeq]
    exact le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono g.1.2))
  have hcovY : (V ⊓ O : Y.left.Opens) ≤ ⨆ g : F, Y.left.basicOpen g.1.1 := fun x hx => by
    obtain ⟨g, hgF, hxg⟩ := Set.mem_iUnion₂.1 (hF hx)
    exact Opens.mem_iSup.2 ⟨⟨g, hgF⟩, hxg⟩
  have hcovX : W ≤ ⨆ g : F, E g := fun x hx => by
    obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (hcovY (x := f.left x) ⟨hAV hx.1, hx.2⟩)
    exact Opens.mem_iSup.2 ⟨g, (hEeq g).ge ⟨hx.1, hg⟩⟩
  have hWc : IsCompact (W : Set X.left) := by
    have h : (W : Set X.left) = ⋃ g : F, (E g : Set X.left) := subset_antisymm
      (fun x hx => Set.mem_iUnion.2 (Opens.mem_iSup.1 (hcovX hx)))
      (Set.iUnion_subset fun g => hEW g)
    rw [h]
    exact isCompact_iUnion fun g => (hA.basicOpen _).isCompact
  let ψ : Γ(Y.left, V) →+* Γ(X.left, W) :=
    (X.left.presheaf.map (homOfLE (inf_le_left : W ≤ A)).op).hom.comp φ
  let s' : Γ(N, W) := s
  have hrun : ∀ g : F, ∃ (n : ℕ) (t : Γ(N, A)), N.res inf_le_left t = ψ g.1.1 ^ n • s' := by
    intro g
    obtain ⟨n, t, ht⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := N) hA).exists_lift
      (φ g.1.1) (N.res (hEW g) s')
    have hle : X.left.basicOpen (ψ g.1.1) ≤ E g :=
      (Scheme.Modules.basicOpen_restrict _ _).le.trans inf_le_right
    obtain ⟨c, hc⟩ := Scheme.Modules.exists_pow_smul_eq_zero_of_isCompact (M := N) hWc (ψ g.1.1)
      (N.res inf_le_left t - ψ g.1.1 ^ n • s') (by
        change N.presheaf.map _ _ = 0
        rw [map_sub, sub_eq_zero]
        change N.res _ (N.res _ _) = N.res _ (_ • _)
        rw [Scheme.Modules.res_res, ← Scheme.Modules.res_res (X.left.basicOpen_le (φ g.1.1)) hle t,
          ht, Scheme.Modules.res_smul, Scheme.Modules.res_smul, Scheme.Modules.res_res]
        simp only [ψ, map_pow, RingHom.comp_apply, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp, ← op_comp, homOfLE_comp])
    refine ⟨c + n, φ g.1.1 ^ c • t, ?_⟩
    rw [smul_sub, sub_eq_zero] at hc
    rw [Scheme.Modules.res_smul, pow_add, mul_smul, ← hc, map_pow]
    rfl
  choose n t ht using hrun
  obtain ⟨L, hL⟩ := Finite.exists_le n
  let t' : F → Γ(N, A) := fun g => φ g.1.1 ^ (L - n g) • t g
  have ht' : ∀ g, N.res inf_le_left (t' g) = ψ g.1.1 ^ L • s' := fun g => by
    rw [show t' g = φ g.1.1 ^ (L - n g) • t g from rfl, Scheme.Modules.res_smul, ht g, map_pow,
      ← mul_smul]
    change (ψ g.1.1 ^ (L - n g) * ψ g.1.1 ^ n g) • s' = _
    rw [← pow_add, Nat.sub_add_cancel (hL g)]
  clear_value t'
  let : Algebra Γ(Y.left, V) Γ(X.left, A) := φ.toAlgebra
  let : Module Γ(Y.left, V) Γ(N, A) := Module.compHom _ φ
  have : IsScalarTower Γ(Y.left, V) Γ(X.left, A) Γ(N, A) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat Γ(Y.left, V) Γ(X.left, A) := f.left.flat_appLE hV hA hAV
  have hb := DModuleMap.isBaseChangeMap_of_bijective
    (bijective_stalkBaseChange_transferUnit f M) hV hA hAV
  let l : Γ(M', V) →ₗ[Γ(Y.left, V)] Γ(N, A) :=
    { toFun := (restrictDSection (transferPullback f M) hAV).comp ((transferUnit f M).app V)
      map_add' := map_add _
      map_smul' := fun r x => hb.map_smul r x }
  have hl : IsBaseChange Γ(X.left, A) l := hb.isBaseChange rfl l fun _ => rfl
  obtain ⟨y, hy⟩ := exists_smul_eq_of_isBaseChange hl (fun g : F => g.1.1 ^ L)
    (fun m hm => exists_smul_eq_of_bijective_res (M := M') hbij (fun g : F => g.1.1)
      (fun g => g.1.2) hcovY L m hm) t' (fun g h => by
    have hker : ∀ z : Γ(N, A), N.res inf_le_left z = 0 → z = 0 := fun z hz =>
      eq_zero_of_restrict_eq_zero f hM hV hVO
        (fun m hm => hbij.1 (hm.trans (map_zero _).symm)) hA hAV z hz
    refine sub_eq_zero.1 (hker _ ?_)
    change N.presheaf.map _ _ = 0
    rw [map_sub, sub_eq_zero]
    change N.res _ (φ _ • t' h) = N.res _ (φ _ • t' g)
    rw [Scheme.Modules.res_smul, Scheme.Modules.res_smul, ht', ht', map_pow, map_pow, map_pow,
      map_pow]
    exact smul_comm (ψ g.1.1 ^ L) (ψ h.1.1 ^ L) s')
  refine ⟨y, TopCat.Sheaf.eq_of_locally_eq' ⟨_, N.isSheaf⟩ E W (fun g => homOfLE (hEW g)) hcovX
    (N.res inf_le_left y) s' fun g => ?_⟩
  change N.res (hEW g) (N.res inf_le_left y) = N.res (hEW g) s'
  have hu : IsUnit (X.left.presheaf.map (homOfLE (hEW g)).op (ψ g.1.1 ^ L)) := by
    rw [map_pow]
    simp only [ψ, RingHom.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, homOfLE_comp]
    exact (RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace (φ g.1.1)).pow L
  refine hu.smul_left_cancel.1 ?_
  rw [← Scheme.Modules.res_smul, ← Scheme.Modules.res_smul, ← ht' g, ← hy g]
  refine congrArg (N.res (hEW g)) (Eq.symm ?_)
  rw [show g.1.1 ^ L • y = φ (g.1.1 ^ L) • y from rfl, Scheme.Modules.res_smul]
  simp only [ψ, RingHom.comp_apply, map_pow]

/-- **Flat inverse images of modules determined on an open are determined on its preimage.** -/
theorem bijective_restriction_transferPullback (hM : isQuasicoherentDModule Y M)
    (hO : ∀ V : Y.left.Opens, IsAffineOpen V → IsCompact ((V ⊓ O : Y.left.Opens) : Set Y.left))
    (hbij : ∀ V : Y.left.Opens,
      Function.Bijective (restrictDSection M (inf_le_left : V ⊓ O ≤ V)))
    (U : X.left.Opens) :
    Function.Bijective (restrictDSection (transferPullback f M)
      (inf_le_left : U ⊓ f.left ⁻¹ᵁ O ≤ U)) := by
  let N := transferPullback f M
  let O' := f.left ⁻¹ᵁ O
  have hcov : ∀ x ∈ U, ∃ (V : Y.left.Opens) (A : X.left.Opens), IsAffineOpen V ∧ IsAffineOpen A ∧
      x ∈ A ∧ A ≤ U ∧ A ≤ f.left ⁻¹ᵁ V := fun x hx => by
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show f.left x ∈ (⊤ : Y.left.Opens) from trivial)
    obtain ⟨A, hA, hxA, hAW⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ f.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
    exact ⟨V, A, hV, hA, hxA, fun y hy => (hAW hy).1, fun y hy => (hAW hy).2⟩
  have hinj : ∀ {V : Y.left.Opens} {A : X.left.Opens}, IsAffineOpen V → IsAffineOpen A →
      A ≤ f.left ⁻¹ᵁ V → ∀ z : DSections N A,
        restrictDSection N (inf_le_left : A ⊓ O' ≤ A) z = 0 → z = 0 := fun hV hA h z hz =>
    eq_zero_of_restrict_eq_zero f hM hV (hO _ hV)
      (fun m hm => (hbij _).1 (hm.trans (map_zero _).symm)) hA h z hz
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => dSections_ext_nhds fun x hx => ?_,
    fun s => ?_⟩
  · obtain ⟨V, A, hV, hA, hxA, hAU, hAV⟩ := hcov x hx
    refine ⟨A, hAU, hxA, (hinj hV hA hAV _ ?_).trans (map_zero _).symm⟩
    rw [restrictDSection_restrictDSection,
      ← restrictDSection_restrictDSection (inf_le_left : U ⊓ O' ≤ U) (inf_le_inf_right O' hAU) z,
      hz, map_zero]
  choose V A hV hA hxA hAU hAV using hcov
  let I := {x : X.left // x ∈ U}
  have hext : ∀ i : I, ∃ t : DSections N (A i.1 i.2),
      restrictDSection N (inf_le_left : A i.1 i.2 ⊓ O' ≤ A i.1 i.2) t =
        restrictDSection N (inf_le_inf_right O' (hAU i.1 i.2)) s := fun i =>
    exists_extension_transferPullback f hM (hV i.1 i.2) (hO _ (hV i.1 i.2)) (hbij _) (hA i.1 i.2)
      (hAV i.1 i.2) _
  choose t ht using hext
  let NM := (forgetAction X).obj N
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, NM.isSheaf⟩
    (fun i : I => A i.1 i.2) U (fun i => homOfLE (hAU i.1 i.2))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxA x hx⟩) t fun i j => by
      change restrictDSection N inf_le_left (t i) = restrictDSection N inf_le_right (t j)
      refine dSections_ext_nhds fun x hx => ?_
      obtain ⟨B, hB, hxB, hBW⟩ := exists_isAffineOpen_mem_and_subset hx
      have h₁ : B ≤ A i.1 i.2 := fun y hy => (hBW hy).1
      have h₂ : B ≤ A j.1 j.2 := fun y hy => (hBW hy).2
      refine ⟨B, hBW, hxB, (restrictDSection_restrictDSection _ _ (t i)).trans
        (Eq.trans ?_ (restrictDSection_restrictDSection _ _ (t j)).symm)⟩
      refine sub_eq_zero.1 (hinj (hV i.1 i.2) hB (h₁.trans (hAV i.1 i.2)) _ ?_)
      rw [map_sub, sub_eq_zero, restrictDSection_restrictDSection,
        restrictDSection_restrictDSection,
        ← restrictDSection_restrictDSection (inf_le_left : A i.1 i.2 ⊓ O' ≤ _)
          (inf_le_inf_right O' h₁) (t i),
        ← restrictDSection_restrictDSection (inf_le_left : A j.1 j.2 ⊓ O' ≤ _)
          (inf_le_inf_right O' h₂) (t j), ht, ht,
        restrictDSection_restrictDSection, restrictDSection_restrictDSection]
  refine ⟨z, dSections_ext_nhds fun x hx => ⟨A x hx.1 ⊓ O', inf_le_inf_right O' (hAU x hx.1),
    ⟨hxA x hx.1, hx.2⟩, ?_⟩⟩
  have hzx : restrictDSection N (hAU x hx.1) z = t ⟨x, hx.1⟩ := hz ⟨x, hx.1⟩
  refine (restrictDSection_restrictDSection _ _ z).trans
    (((restrictDSection_restrictDSection (hAU x hx.1) inf_le_left z).symm.trans
      (congrArg _ hzx)).trans (ht ⟨x, hx.1⟩))

end LanglandsSatake

end

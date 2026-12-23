/-
The trace property at a block of variables.
-/
import Canon.Lemmas.FoamCategories.KRSS.BlockTensor
import Canon.Lemmas.FoamCategories.KRSS.BlockTransport
import Canon.Lemmas.Soergel.Rasmussen.TraceBalanced
import Canon.Lemmas.Soergel.Yified.BoxSwap
import Canon.Lemmas.Soergel.Yified.BoxEquiv

/-!
# The trace property at a block

Let `A` be the extension, by the variables of a block, of a complex `A'` over the other variables.
Then the Hochschild cohomology of `A ⊗ M` in the variables outside the block is that of `M ⊗ A`,
compatibly with the differentials and with the two actions of each variable of the block, so the
reduced homologies at the block agree.

## Main definitions

* `FoamCat.restrictHochschild`: forgetting the variables outside of a set.
* `FoamCat.traceHochschild`: the exchange of two factors that are free on the right.
* `FoamCat.VariableExtension.blockTrace`: the exchange at a block.

## Main results

* `FoamCat.VariableExtension.nonempty_reducedBlockHomology_tensor_comm`.
-/

open TensorProduct

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k] {r s n N : ℕ}

section Restrict

variable (f : Fin s ↪ Fin N) {S : Finset (Fin N)} (hS : S = Finset.univ.map f)
  (X : BimoduleComplex k N)

/-- The subsets of a set of variables in terms of a numbering of its elements. -/
def restrictSubsets :
    {J : Finset (Fin s) // J ⊆ Finset.univ} ≃ {I : Finset (Fin N) // I ⊆ S} where
  toFun J := ⟨J.1.map f, hS ▸ Finset.map_subset_map.mpr J.2⟩
  invFun I := ⟨I.1.preimage f f.injective.injOn, Finset.subset_univ _⟩
  left_inv J := Subtype.ext (Finset.ext fun q => by simp)
  right_inv I := Subtype.ext (Finset.ext fun i => by
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hi => ?_⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp (hS ▸ I.2 hi)
    exact ⟨q, hi, rfl⟩)

/-- Cochains of a set of variables as cochains over those variables alone. -/
def restrictCochains :
    X.KoszulCochains S ≃ₗ[k] (X.restrictVariables f).KoszulCochains Finset.univ :=
  LinearEquiv.funCongrLeft k X.carrier (restrictSubsets f hS)

theorem koszulSign_map (hf : StrictMono f) (J : Finset (Fin s)) (q : Fin s) :
    koszulSign (J.map f) (f q) = koszulSign J q := by
  simp [koszulSign, Finset.filter_map, hf.lt_iff_lt]

theorem restrictCochains_koszulOn (hf : StrictMono f) (φ : X.KoszulCochains S) :
    restrictCochains f hS X (X.koszulOn S φ) =
      (X.restrictVariables f).koszulOn Finset.univ (restrictCochains f hS X φ) := by
  funext J
  subst hS
  show X.koszulOn (Finset.univ.map f) φ (restrictSubsets f rfl J) = _
  simp only [koszulOn, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    componentwise_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun q _ => congrArg (X.theta (f q)) ?_
  show X.exteriorMul (Finset.univ.map f) (f q) φ ⟨J.1.map f, _⟩ =
    (X.restrictVariables f).exteriorMul Finset.univ q _ J
  rw [exteriorMul_apply, exteriorMul_apply, koszulSign_map f hf]
  simp only [Finset.mem_map']
  refine if_congr Iff.rfl (congrArg (koszulSign J.1 q • ·) (congrArg φ (Subtype.ext ?_))) rfl
  exact (Finset.map_erase f J.1 q).symm

/-- Hochschild cohomology in a set of variables is that over those variables alone. -/
def restrictHochschild (hf : StrictMono f) :
    X.HochschildTotal S ≃ₗ[k] (X.restrictVariables f).HochschildTotal Finset.univ :=
  have h : (LinearMap.ker (X.koszulOn S)).map (restrictCochains f hS X).toLinearMap =
      LinearMap.ker ((X.restrictVariables f).koszulOn Finset.univ) := by
    ext ψ
    obtain ⟨φ, rfl⟩ := (restrictCochains f hS X).surjective ψ
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, ← restrictCochains_koszulOn f hS X hf, LinearEquiv.map_eq_zero_iff]
  Submodule.Quotient.equiv _ _ ((restrictCochains f hS X).ofSubmodules _ _ h) (by
    ext ⟨ψ, hψ⟩
    constructor
    · rintro ⟨v, ⟨φ, hφ⟩, hv⟩
      exact ⟨restrictCochains f hS X φ, (restrictCochains_koszulOn f hS X hf φ).symm.trans
        ((congrArg _ hφ).trans (congrArg Subtype.val hv))⟩
    · rintro ⟨χ, hχ⟩
      obtain ⟨φ, rfl⟩ := (restrictCochains f hS X).surjective χ
      refine ⟨⟨X.koszulOn S φ, LinearMap.mem_ker.mpr
        (LinearMap.congr_fun (X.koszulOn_mul_self S) φ)⟩, ⟨φ, rfl⟩, Subtype.ext ?_⟩
      exact (restrictCochains_koszulOn f hS X hf φ).trans hχ)

theorem restrictHochschild_hochschildEnd (hf : StrictMono f) (g : X.biCentralizer)
    (g' : (X.restrictVariables f).biCentralizer) (h : ∀ x, g'.1 x = g.1 x)
    (z : X.HochschildTotal S) :
    restrictHochschild f hS X hf (X.hochschildEnd S g z) =
      (X.restrictVariables f).hochschildEnd Finset.univ g'
        (restrictHochschild f hS X hf z) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun J => (h _).symm))

theorem restrictHochschild_mem_iff (hf : StrictMono f) {a j b : ℤ} (z : X.HochschildTotal S) :
    restrictHochschild f hS X hf z ∈
        (X.restrictVariables f).hochschildPiece Finset.univ a j b ↔
      z ∈ X.hochschildPiece S a j b := by
  have hmem : ∀ φ : X.KoszulCochains S,
      restrictCochains f hS X φ ∈ (X.restrictVariables f).koszulPiece Finset.univ a j b ↔
        φ ∈ X.koszulPiece S a j b := fun φ => by
    rw [mem_koszulPiece, mem_koszulPiece, ← (restrictSubsets f hS).forall_congr_right]
    refine forall_congr' fun J => ?_
    show φ (restrictSubsets f hS J) ∈ X.piece _ _ ∧ _ ↔ _
    rw [show (restrictSubsets f hS J).1.card = J.1.card from Finset.card_map f]
    rfl
  constructor
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨φ, hφ⟩ := (restrictCochains f hS X).surjective ψ.1
    have hk : φ ∈ LinearMap.ker (X.koszulOn S) := by
      rw [LinearMap.mem_ker, ← (restrictCochains f hS X).map_eq_zero_iff,
        restrictCochains_koszulOn f hS X hf, hφ]
      exact ψ.2
    refine ⟨⟨φ, hk⟩, (hmem φ).mp (hφ.symm ▸ hψ), (restrictHochschild f hS X hf).injective ?_⟩
    exact (congrArg Submodule.Quotient.mk (Subtype.ext hφ)).trans h
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨restrictCochains f hS X v.1, by
      rw [LinearMap.mem_ker, ← restrictCochains_koszulOn f hS X hf, LinearMap.mem_ker.mp v.2,
        map_zero]⟩, (hmem v.1).mpr hv, rfl⟩

end Restrict

section Congr

variable {X Y : BimoduleComplex k n} (L : X.carrier ≃ₗ[k] Y.carrier)
  (hL : IsBimodHom X Y 0 0 L.toLinearMap)

/-- An isomorphism of bimodules on Hochschild cohomology. -/
def hochschildCongr (S : Finset (Fin n)) : X.HochschildTotal S ≃ₗ[k] Y.HochschildTotal S :=
  LinearEquiv.ofLinearMap (hochschildHom S X Y ⟨_, hL.mem_biHom⟩)
    (hochschildHom S Y X ⟨_, (IsBimodHom.symm L hL).mem_biHom⟩)
    (by
      rw [← hochschildHom_comp, ← hochschildHom_id S (M := Y)]
      exact congrArg _ (Subtype.ext (LinearMap.ext L.apply_symm_apply)))
    (by
      rw [← hochschildHom_comp, ← hochschildHom_id S (M := X)]
      exact congrArg _ (Subtype.ext (LinearMap.ext L.symm_apply_apply)))

theorem hochschildCongr_mem_iff (S : Finset (Fin n)) {a j b : ℤ} (z : X.HochschildTotal S) :
    hochschildCongr L hL S z ∈ Y.hochschildPiece S a j b ↔ z ∈ X.hochschildPiece S a j b := by
  constructor
  · intro h
    have h' := hochschildHom_mem_hochschildPiece S (IsBimodHom.symm L hL) h
    rw [add_zero, add_zero] at h'
    exact (hochschildCongr L hL S).symm_apply_apply z ▸ h'
  · intro h
    have h' := hochschildHom_mem_hochschildPiece S hL h
    rwa [add_zero, add_zero] at h'

end Congr

section Trace

variable {P Q : BimoduleComplex k n} (hP : P.RightFree) (hQ : Q.RightFree)

/-- Hochschild cohomology does not depend on the order of two factors that are free on the
right. -/
def traceHochschild :
    (P.tensor Q).HochschildTotal Finset.univ ≃ₗ[k] (Q.tensor P).HochschildTotal Finset.univ :=
  (boxHochschildEquiv Q hP).symm ≪≫ₗ
    LinearEquiv.ofLinearMap (swapHochschild P Q) (swapHochschild Q P)
      (swapHochschild_comp_swapHochschild Q P) (swapHochschild_comp_swapHochschild P Q) ≪≫ₗ
    boxHochschildEquiv P hQ

theorem traceHochschild_hochschildEnd {G : (boxtimes P Q).biCentralizer}
    {G' : (boxtimes Q P).biCentralizer} {g : (P.tensor Q).biCentralizer}
    {g' : (Q.tensor P).biCentralizer} (hg : ∀ v, g.1 (boxQuot P Q v) = boxQuot P Q (G.1 v))
    (hg' : ∀ v, g'.1 (boxQuot Q P v) = boxQuot Q P (G'.1 v))
    (hG : ∀ v, G'.1 (swapCarrier P Q v) = swapCarrier P Q (G.1 v))
    (z : (P.tensor Q).HochschildTotal Finset.univ) :
    traceHochschild hP hQ ((P.tensor Q).hochschildEnd Finset.univ g z) =
      (Q.tensor P).hochschildEnd Finset.univ g' (traceHochschild hP hQ z) := by
  obtain ⟨y, rfl⟩ := (boxHochschildEquiv Q hP).surjective z
  rw [show (P.tensor Q).hochschildEnd Finset.univ g (boxHochschildEquiv Q hP y) =
    boxHochschildEquiv Q hP ((boxtimes P Q).hochschildEnd Finset.univ G y) from
      (LinearMap.congr_fun (boxHochschildEquiv_hochschildEnd hP G g hg) y).symm]
  simp only [traceHochschild, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.coe_ofLinearMap]
  rw [show swapHochschild P Q ((boxtimes P Q).hochschildEnd Finset.univ G y) = _ from
    LinearMap.congr_fun (swapHochschild_hochschildEnd P Q hG) y]
  exact LinearMap.congr_fun (boxHochschildEquiv_hochschildEnd hQ G' g' hg') _

theorem traceHochschild_mem {a j b : ℤ} {z : (P.tensor Q).HochschildTotal Finset.univ}
    (hz : z ∈ (P.tensor Q).hochschildPiece Finset.univ a j b) :
    traceHochschild hP hQ z ∈ (Q.tensor P).hochschildPiece Finset.univ a j b := by
  have h := map_hochschildPiece_boxHochschildEquiv (N := Q) hP (a - 2 * n) j b
  rw [sub_add_cancel] at h
  obtain ⟨y, hy, rfl⟩ := h.ge hz
  have h' := map_hochschildPiece_boxHochschildEquiv (N := P) hQ (a - 2 * n) j b
  rw [sub_add_cancel] at h'
  refine h'.le ⟨_, swapHochschild_mem_hochschildPiece P Q hy, ?_⟩
  simp [traceHochschild]

theorem traceHochschild_mem_iff {a j b : ℤ} (z : (P.tensor Q).HochschildTotal Finset.univ) :
    traceHochschild hP hQ z ∈ (Q.tensor P).hochschildPiece Finset.univ a j b ↔
      z ∈ (P.tensor Q).hochschildPiece Finset.univ a j b :=
  ⟨fun h => (traceHochschild hP hQ).symm_apply_apply z ▸ traceHochschild_mem hQ hP h,
    traceHochschild_mem hP hQ⟩

end Trace

namespace VariableExtension

variable {e : Fin r ⊕ Fin s ≃ Fin N} {A' : BimoduleComplex k s} {A : BimoduleComplex k N}
  (E : VariableExtension e A' A) {M : BimoduleComplex k N} (hA' : A'.RightFree)
  (hM : M.RightFree) (hf : StrictMono fun q => e (Sum.inr q)) {S : Finset (Fin N)}
  (hS : S = Finset.univ.map (Function.Embedding.inr.trans e.toEmbedding))

/-- Hochschild cohomology outside a block of the tensor product with an extension by the
variables of the block does not depend on the order of the factors. -/
def blockTrace : (A.tensor M).HochschildTotal S ≃ₗ[k] (M.tensor A).HochschildTotal S :=
  restrictHochschild _ hS (A.tensor M) hf ≪≫ₗ
    (hochschildCongr (E.leftEquiv M) (E.leftEquiv_isBimodHom M) Finset.univ).symm ≪≫ₗ
    traceHochschild hA' (rightFree_outer hM) ≪≫ₗ
    hochschildCongr (E.rightEquiv M) (E.rightEquiv_isBimodHom M) Finset.univ ≪≫ₗ
    (restrictHochschild _ hS (M.tensor A) hf).symm

theorem blockTrace_mem_iff {a j b : ℤ} (z : (A.tensor M).HochschildTotal S) :
    E.blockTrace hA' hM hf hS z ∈ (M.tensor A).hochschildPiece S a j b ↔
      z ∈ (A.tensor M).hochschildPiece S a j b := by
  simp only [blockTrace, LinearEquiv.trans_apply]
  refine (restrictHochschild_mem_iff _ hS (M.tensor A) hf _).symm.trans ?_
  rw [LinearEquiv.apply_symm_apply]
  refine (hochschildCongr_mem_iff _ _ _ _).trans ((traceHochschild_mem_iff _ _ _).trans
    (((hochschildCongr_mem_iff _ (E.leftEquiv_isBimodHom M) _ _).symm.trans ?_).trans
      (restrictHochschild_mem_iff _ hS (A.tensor M) hf z)))
  exact Iff.of_eq (congrArg (· ∈ _) (LinearEquiv.apply_symm_apply _ _))

/-- An operator of `A ⊗ M` and one of `M ⊗ A` that come from operators over the ground ring
exchanged by the swap are exchanged at the block. -/
theorem blockTrace_hochschildEnd {G : (boxtimes A' (outer e M)).biCentralizer}
    {G' : (boxtimes (outer e M) A').biCentralizer} {g : (A.tensor M).biCentralizer}
    {g' : (M.tensor A).biCentralizer}
    (hg : ∀ v, g.1 (E.leftEquiv M (boxQuot A' (outer e M) v)) =
      E.leftEquiv M (boxQuot A' (outer e M) (G.1 v)))
    (hg' : ∀ v, g'.1 (E.rightEquiv M (boxQuot (outer e M) A' v)) =
      E.rightEquiv M (boxQuot (outer e M) A' (G'.1 v)))
    (hG : ∀ v, G'.1 (swapCarrier A' (outer e M) v) = swapCarrier A' (outer e M) (G.1 v))
    (z : (A.tensor M).HochschildTotal S) :
    E.blockTrace hA' hM hf hS ((A.tensor M).hochschildEnd S g z) =
      (M.tensor A).hochschildEnd S g' (E.blockTrace hA' hM hf hS z) := by
  have hg₁ : ∀ {X : BimoduleComplex k N} (u : X.biCentralizer),
      u.1 ∈ (outer e X).biCentralizer := fun u =>
    mem_biCentralizer_of_mem_biHom ⟨fun q => (mem_biHom_of_mem_biCentralizer u.2).1 _,
      fun q => (mem_biHom_of_mem_biCentralizer u.2).2 _⟩
  have conj : ∀ {X : BimoduleComplex k N} {Y : BimoduleComplex k s}
      (L : Y.carrier ≃ₗ[k] (outer e X).carrier) (_ : IsBimodHom Y (outer e X) 0 0 L.toLinearMap)
      (u : X.biCentralizer), L.symm.toLinearMap ∘ₗ u.1 ∘ₗ L.toLinearMap ∈ Y.biCentralizer :=
    fun L hL u => mem_biCentralizer_of_mem_biHom (biHom_comp (IsBimodHom.symm L hL).mem_biHom
      (biHom_comp (mem_biHom_of_mem_biCentralizer (hg₁ u)) hL.mem_biHom))
  let g₀ : (A'.tensor (outer e M)).biCentralizer :=
    ⟨_, conj (E.leftEquiv M) (E.leftEquiv_isBimodHom M) g⟩
  let g₀' : ((outer e M).tensor A').biCentralizer :=
    ⟨_, conj (E.rightEquiv M) (E.rightEquiv_isBimodHom M) g'⟩
  have hl : ∀ y, hochschildCongr (E.leftEquiv M) (E.leftEquiv_isBimodHom M) Finset.univ
      ((A'.tensor (outer e M)).hochschildEnd Finset.univ g₀ y) =
        (outer e (A.tensor M)).hochschildEnd Finset.univ ⟨g.1, hg₁ g⟩
          (hochschildCongr (E.leftEquiv M) (E.leftEquiv_isBimodHom M) Finset.univ y) :=
    hochschildHom_hochschildEnd _ _ g₀ _ fun x => (E.leftEquiv M).apply_symm_apply _
  have hr : ∀ y, hochschildCongr (E.rightEquiv M) (E.rightEquiv_isBimodHom M) Finset.univ
      (((outer e M).tensor A').hochschildEnd Finset.univ g₀' y) =
        (outer e (M.tensor A)).hochschildEnd Finset.univ ⟨g'.1, hg₁ g'⟩
          (hochschildCongr (E.rightEquiv M) (E.rightEquiv_isBimodHom M) Finset.univ y) :=
    hochschildHom_hochschildEnd _ _ g₀' _ fun x => (E.rightEquiv M).apply_symm_apply _
  simp only [blockTrace, LinearEquiv.trans_apply]
  refine (LinearEquiv.symm_apply_eq _).mpr (Eq.trans ?_
    (restrictHochschild_hochschildEnd _ hS _ hf g' ⟨g'.1, hg₁ g'⟩ (fun _ => rfl) _).symm)
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans (congrArg _ ?_) (hr _)
  refine Eq.trans (congrArg _ ?_) (traceHochschild_hochschildEnd hA' (rightFree_outer hM)
    (G := G) (G' := G') (g := g₀) (fun v => (LinearEquiv.symm_apply_eq _).mpr (hg v))
    (fun v => (LinearEquiv.symm_apply_eq _).mpr (hg' v)) hG _)
  refine (LinearEquiv.symm_apply_eq _).mpr
    ((restrictHochschild_hochschildEnd _ hS _ hf g ⟨g.1, hg₁ g⟩ (fun _ => rfl) z).trans
      (Eq.trans ?_ (hl _).symm))
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _).symm

/-- An operator of `M` of homological degree zero that commutes with the variables outside the
block is exchanged at the block with itself. -/
theorem blockTrace_hochschildEnd_map {f : Module.End k M.carrier}
    (hf' : f ∈ biHom (outer e M) (outer e M)) {c : ℤ} (hc : M.HasBidegree f c 0)
    {g : (A.tensor M).biCentralizer} {g' : (M.tensor A).biCentralizer}
    (hg : ∀ a m, g.1 (tmul A M a m) = tmul A M a (f m))
    (hg' : ∀ m a, g'.1 (tmul M A m a) = tmul M A (f m) a)
    (z : (A.tensor M).HochschildTotal S) :
    E.blockTrace hA' hM hf hS ((A.tensor M).hochschildEnd S g z) =
      (M.tensor A).hochschildEnd S g' (E.blockTrace hA' hM hf hS z) := by
  have hid : LinearMap.id ∈ biHom A' A' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine E.blockTrace_hochschildEnd hA' hM hf hS
    (G := ⟨_, mem_biCentralizer_of_mem_biHom (tensorProductMap_mem_biHom hid hf')⟩)
    (G' := ⟨_, mem_biCentralizer_of_mem_biHom (tensorProductMap_mem_biHom hf' hid)⟩)
    (fun v => ?_) (fun v => ?_) (fun v => ?_) z
  · exact LinearMap.congr_fun (f := g.1 ∘ₗ (E.leftEquiv M).toLinearMap ∘ₗ boxQuot A' (outer e M))
      (g := (E.leftEquiv M).toLinearMap ∘ₗ boxQuot A' (outer e M) ∘ₗ
        TensorProduct.map LinearMap.id f)
      (TensorProduct.ext' fun a m => hg (E.incl a) m) v
  · exact LinearMap.congr_fun
      (f := g'.1 ∘ₗ (E.rightEquiv M).toLinearMap ∘ₗ boxQuot (outer e M) A')
      (g := (E.rightEquiv M).toLinearMap ∘ₗ boxQuot (outer e M) A' ∘ₗ
        TensorProduct.map f LinearMap.id)
      (TensorProduct.ext' fun m a => hg' m (E.incl a)) v
  · exact (signedSwap_map_right A' (outer e M) f c (fun a b x hx => by
      have h := hc a b x hx
      rwa [add_zero] at h) v).symm

theorem blockTrace_hochschildDifferential (z : (A.tensor M).HochschildTotal S) :
    E.blockTrace hA' hM hf hS ((A.tensor M).hochschildDifferential S z) =
      (M.tensor A).hochschildDifferential S (E.blockTrace hA' hM hf hS z) :=
  E.blockTrace_hochschildEnd hA' hM hf hS
    (G := ⟨_, d_mem_biCentralizer (boxtimes A' (outer e M))⟩)
    (G' := ⟨_, d_mem_biCentralizer (boxtimes (outer e M) A')⟩)
    (fun v => (E.leftEquiv_d M _).symm.trans (congrArg (E.leftEquiv M)
      (LinearMap.congr_fun (f := (A'.tensor (outer e M)).d ∘ₗ boxQuot A' (outer e M))
        (g := boxQuot A' (outer e M) ∘ₗ tensorD A' (outer e M))
        (TensorProduct.ext' fun _ _ => rfl) v)))
    (fun v => (E.rightEquiv_d M _).symm.trans (congrArg (E.rightEquiv M)
      (LinearMap.congr_fun (f := ((outer e M).tensor A').d ∘ₗ boxQuot (outer e M) A')
        (g := boxQuot (outer e M) A' ∘ₗ tensorD (outer e M) A')
        (TensorProduct.ext' fun _ _ => rfl) v)))
    (fun v => (LinearMap.congr_fun (signedSwap_comp_tensorD A' (outer e M)) v).symm) z

include E hA' hM hf in
/-- **The trace at a block.** The reduced homology at the block of the tensor product with an
extension by the variables of the block does not depend on the order of the factors. -/
theorem nonempty_reducedBlockHomology_tensor_comm (hr : 1 ≤ r)
    (hS : outsideBlock N r = Finset.univ.map (Function.Embedding.inr.trans e.toEmbedding))
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (A.tensor M) r a j b ≃ₗ[k]
      ReducedBlockHomology (M.tensor A) r a j b) := by
  have hblock : ∀ i : Fin N, i.val < r → ∃ l, e (Sum.inl l) = i := fun i hi => by
    obtain ⟨x, rfl⟩ := e.surjective i
    rcases x with l | q
    · exact ⟨l, rfl⟩
    · have h : e (Sum.inr q) ∈ outsideBlock N r := hS.symm ▸ Finset.mem_map.mpr
        ⟨q, Finset.mem_univ q, rfl⟩
      exact absurd (Finset.mem_filter.mp h).2 (by omega)
  set Φ := E.blockTrace hA' hM hf hS
  have hX : ∀ i : Fin N, i.val < r → ∀ z, Φ (TwistedAction.hochschildX _ _ i z) =
      TwistedAction.hochschildX _ _ i (Φ z) := fun i hi => by
    obtain ⟨l, rfl⟩ := hblock i hi
    refine E.blockTrace_hochschildEnd_map hA' hM hf hS
      (f := M.xl (e (Sum.inl l))) ⟨fun q x => M.xl_comm_apply _ _ x,
        fun q x => M.xl_xr_comm_apply _ _ x⟩ (c := 2)
      (fun a b x hx => by simpa using M.xl_mem _ a b x hx) (fun a m => ?_) fun m a => rfl
    exact (congrArg (tmul A M · m) (E.xl_eq_xr l a)).trans (xr_tmul A M _ a m)
  have hθ : ∀ i : Fin N, i.val < r → ∀ z,
      Φ ((A.tensor M).hochschildEnd _ ⟨(A.tensor M).theta i, theta_mem_biCentralizer _ i⟩ z) =
        (M.tensor A).hochschildEnd _ ⟨(M.tensor A).theta i, theta_mem_biCentralizer _ i⟩ (Φ z) :=
    fun i hi => by
    obtain ⟨l, rfl⟩ := hblock i hi
    refine E.blockTrace_hochschildEnd_map hA' hM hf hS
      (f := M.theta (e (Sum.inl l))) ⟨fun q x => ?_, fun q x => ?_⟩ (c := 2)
      (fun a b x hx => by
        simpa [theta] using sub_mem (M.xl_mem _ a b x hx) (M.xr_mem _ a b x hx))
      (fun a m => ?_) fun m a => ?_
    · exact (mem_biHom_of_mem_biCentralizer (M.theta_mem_biCentralizer _)).1 _ x
    · exact (mem_biHom_of_mem_biCentralizer (M.theta_mem_biCentralizer _)).2 _ x
    · show tmul A M (A.xl _ a) m - tmul A M a (M.xr _ m) = tmul A M a (M.theta _ m)
      rw [E.xl_eq_xr, xr_tmul]
      exact (map_sub (tmulₗ A M a) _ _).symm
    · show tmul M A (M.xl _ m) a - tmul M A m (A.xr _ a) = tmul M A (M.theta _ m) a
      rw [← E.xl_eq_xr, ← xr_tmul]
      exact (LinearMap.congr_fun (map_sub (tmulₗ M A) _ _) a).symm
  have hinv : ∀ z, Φ z ∈ blockInvariants (M.tensor A) r ↔ z ∈ blockInvariants (A.tensor M) r :=
    fun z => by
    simp only [blockInvariants, Submodule.mem_iInf, LinearMap.mem_ker]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [← hθ i hi, LinearEquiv.map_eq_zero_iff]
  have hinv' : (blockInvariants (A.tensor M) r).map Φ.toLinearMap =
      blockInvariants (M.tensor A) r := by
    ext z
    rw [Submodule.mem_map_equiv, ← hinv, LinearEquiv.apply_symm_apply]
  refine ⟨reducedBlockHomologyEquivOfInjective Φ.toLinearMap Φ.injective 1 (fun x => ?_) ?_
    hinv' ?_⟩
  · rw [Units.val_one, one_smul]
    exact (E.blockTrace_hochschildDifferential hA' hM hf hS x).symm
  · ext z
    rw [Submodule.mem_map_equiv, Submodule.mem_inf, Submodule.mem_inf,
      ← E.blockTrace_mem_iff hA' hM hf hS, ← hinv, LinearEquiv.apply_symm_apply]
  · simp only [blockMultiples, Submodule.map_iSup]
    refine iSup_congr fun i => iSup_congr fun hi => ?_
    rw [← hinv', ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (fun F => (blockInvariants (A.tensor M) r).map F)
      (LinearMap.ext (hX i (by omega)))

end VariableExtension

end FoamCat

end

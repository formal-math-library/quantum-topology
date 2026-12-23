/-
The entries of a holonomy in the coend algebra and their relations.
-/
import Canon.Lemmas.FockRosly.EntryLegs

/-!
# Entries in the coend algebra

* `entryAt`, `entry`: the entries of an edge at a family and in a representation.
* `entry_natural`, `entry_trivial`: naturality and the value at the trivial representation.
* `entry_mul_self`, `entry_exchange`: after the crossings, the product of two entries of one edge
  and the exchange of entries of two edges.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct Function

open Combinatorics.CiliatedGraph (EntrySpace)

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Cast

variable {U U' Z : HadicWeightRep Λ B α}

/-- Transport there and back is the identity. -/
theorem eqToHom_cancel (h : U = U') (h' : U' = U) (u : U.M) :
    (eqToHom h').hom ((eqToHom h).hom u) = u := by
  subst h
  rfl

theorem dualHom_unitTgt (h : U = 𝟙_ (HadicWeightRep Λ B α))
    (h' : U' = 𝟙_ (HadicWeightRep Λ B α)) :
    (dualHom (eqToHom (h.trans h'.symm))).hom (unitTgt h') = unitTgt h := by
  subst h
  subst h'
  rfl

theorem eqToHom_unitSrc (h : U = 𝟙_ (HadicWeightRep Λ B α))
    (h' : U' = 𝟙_ (HadicWeightRep Λ B α)) :
    (eqToHom (h.trans h'.symm)).hom (unitSrc h) = unitSrc h' := by
  subst h
  subst h'
  rfl

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The product of two units. -/
def unitMul (h : U = 𝟙_ (HadicWeightRep Λ B α)) (h' : U' = 𝟙_ (HadicWeightRep Λ B α))
    (hZ : Z = 𝟙_ (HadicWeightRep Λ B α)) : U ⊗ U' ⟶ Z :=
  (eqToHom h ⊗ₘ eqToHom h') ≫ (λ_ (𝟙_ (HadicWeightRep Λ B α))).hom ≫ eqToHom hZ.symm

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem dualHom_unitMul (h : U = 𝟙_ (HadicWeightRep Λ B α))
    (h' : U' = 𝟙_ (HadicWeightRep Λ B α)) (hZ : Z = 𝟙_ (HadicWeightRep Λ B α)) :
    dualTensorMap U U' (unitTgt h' ⊗ₜ[ℂ⟦X⟧] unitTgt h) =
      (dualHom (unitMul h h' hZ)).hom (unitTgt hZ) := by
  subst h
  subst h'
  subst hZ
  refine TensorProduct.ext' fun (r : ℂ⟦X⟧) (s : ℂ⟦X⟧) => ?_
  change (1 * r) * (1 * s) = 1 * (r * s)
  simp only [one_mul]

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem unitMul_unitSrc (h : U = 𝟙_ (HadicWeightRep Λ B α))
    (h' : U' = 𝟙_ (HadicWeightRep Λ B α)) (hZ : Z = 𝟙_ (HadicWeightRep Λ B α)) :
    unitSrc hZ = (unitMul h h' hZ).hom (unitSrc h ⊗ₜ[ℂ⟦X⟧] unitSrc h') := by
  subst h
  subst h'
  subst hZ
  exact (one_smul ℂ⟦X⟧ (1 : ℂ⟦X⟧)).symm

end Cast

variable {S : Type} [DecidableEq S] [BraidedCategory (HadicWeightRep Λ B α)]
  {LL : List (List (S × Bool))}

theorem entryLegs_unit_tgt {x : S → HadicWeightRep Λ B α} {e e' : S} (h : e' ≠ e)
    (hu : x e' = 𝟙_ (HadicWeightRep Λ B α)) (φ : Leg (dg x) (e, true))
    (v : Leg (dg x) (e, false)) : entryLegs x e φ v (e', true) = unitTgt hu :=
  (entryLegs_of_ne (p := (e', true)) h φ v).trans (unitLegs_tgt hu)

theorem entryLegs_unit_src {x : S → HadicWeightRep Λ B α} {e e' : S} (h : e' ≠ e)
    (hu : x e' = 𝟙_ (HadicWeightRep Λ B α)) (φ : Leg (dg x) (e, true))
    (v : Leg (dg x) (e, false)) : entryLegs x e φ v (e', false) = unitSrc hu :=
  (entryLegs_of_ne (p := (e', false)) h φ v).trans (unitLegs_src hu)

/-- The entries of the edge `e` at the family `x`. -/
def entryAt (hLL : Covers LL) (x : S → HadicWeightRep Λ B α) (e : S) :
    EntrySpace (x e) →ₗ[ℂ⟦X⟧] Model (Λ := Λ) (B := B) (α := α) LL :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ⟦X⟧ (fun φ v => cls LL x (entryLegs x e φ v))
    (fun φ φ' v => by
      have h := linearAt_cls hLL x (e, true) (entryLegs x e φ v)
      rw [funext fun u => congrArg (cls LL x) (update_entryLegs_tgt (x := x) e φ u v)] at h
      exact h.map_add φ φ')
    (fun r φ v => by
      have h := linearAt_cls hLL x (e, true) (entryLegs x e φ v)
      rw [funext fun u => congrArg (cls LL x) (update_entryLegs_tgt (x := x) e φ u v)] at h
      exact h.map_smul r φ)
    (fun φ v v' => by
      have h := linearAt_cls hLL x (e, false) (entryLegs x e φ v)
      rw [funext fun u => congrArg (cls LL x) (update_entryLegs_src (x := x) e φ v u)] at h
      exact h.map_add v v')
    (fun r φ v => by
      have h := linearAt_cls hLL x (e, false) (entryLegs x e φ v)
      rw [funext fun u => congrArg (cls LL x) (update_entryLegs_src (x := x) e φ v u)] at h
      exact h.map_smul r v)

/-- The family with `W` at `e` and units elsewhere. -/
def singleFam (e : S) (W : HadicWeightRep Λ B α) : S → HadicWeightRep Λ B α :=
  update (fun _ => 𝟙_ (HadicWeightRep Λ B α)) e W

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem singleAt_singleFam (e : S) (W : HadicWeightRep Λ B α) : SingleAt (singleFam e W) e :=
  fun _ h => update_of_ne h _ _

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem singleFam_self (e : S) (W : HadicWeightRep Λ B α) : singleFam e W e = W :=
  update_self ..

/-- The entries of the edge `e` in the representation `W`. -/
def entry (hLL : Covers LL) (e : S) (W : HadicWeightRep Λ B α) :
    EntrySpace W →ₗ[ℂ⟦X⟧] Model (Λ := Λ) (B := B) (α := α) LL :=
  entryAt hLL (singleFam e W) e ∘ₗ TensorProduct.map
    (eqToHom (congrArg dual (singleFam_self e W).symm)).hom (eqToHom (singleFam_self e W).symm).hom

/-- The entries computed at any family supported at the edge. -/
theorem entry_tmul (hLL : Covers LL) {e : S} {x : S → HadicWeightRep Λ B α} (hx : SingleAt x e)
    {W : HadicWeightRep Λ B α} (h : x e = W) (φ : (dual W).M) (v : W.M) :
    entry hLL e W (φ ⊗ₜ[ℂ⟦X⟧] v) =
      cls LL x (entryLegs x e ((eqToHom (congrArg dual h.symm)).hom φ)
        ((eqToHom h.symm).hom v)) := by
  obtain rfl : singleFam e W = x := funext fun e' => by
    by_cases he : e' = e
    · rw [he, singleFam_self, h]
    · rw [singleAt_singleFam e W e' he, hx e' he]
  rfl

/-- The entries at a family supported at the edge are those in its representation there. -/
theorem entry_eq_entryAt (hLL : Covers LL) {e : S} {x : S → HadicWeightRep Λ B α}
    (hx : SingleAt x e) : entry hLL e (x e) = entryAt hLL x e :=
  TensorProduct.ext' fun φ v => entry_tmul hLL hx rfl φ v

/-- The entries are natural in the representation. -/
theorem entry_natural (hLL : Covers LL) (e : S) {W W' : HadicWeightRep Λ B α} (g : W ⟶ W')
    (φ : (dual W').M) (v : W.M) :
    entry hLL e W ((dualHom g).hom φ ⊗ₜ[ℂ⟦X⟧] v) = entry hLL e W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, SingleAt x e ∧ x e = W :=
    ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, SingleAt y e ∧ y e = W' :=
    ⟨_, singleAt_singleFam e W', singleFam_self e W'⟩
  let F : x ⟶ y := fun e' =>
    if h : e' = e then (by subst h; exact g) else eqToHom ((hx e' h).trans (hy e' h).symm)
  have hF : F e = g := dif_pos rfl
  rw [entry_eq_entryAt hLL hx, entry_eq_entryAt hLL hy]
  refine cls_hom LL F (fun e' => ?_) fun e' => ?_
  · by_cases h : e' = e
    · subst h
      rw [hF]
      exact (entryLegs_tgt e' _ _).trans
        (congrArg (dualHom g).hom (entryLegs_tgt e' φ (g.hom v))).symm
    · rw [show F e' = eqToHom ((hx e' h).trans (hy e' h).symm) from dif_neg h]
      exact (entryLegs_unit_tgt h (hx e' h) _ _).trans ((dualHom_unitTgt (hx e' h)
          (hy e' h)).symm.trans
        (congrArg (dualHom _).hom (entryLegs_unit_tgt h (hy e' h) _ _).symm))
  · by_cases h : e' = e
    · subst h
      rw [hF]
      exact (entryLegs_src e' _ _).trans
        (congrArg g.hom (entryLegs_src e' ((dualHom g).hom φ) v)).symm
    · rw [show F e' = eqToHom ((hx e' h).trans (hy e' h).symm) from dif_neg h]
      exact (entryLegs_unit_src h (hy e' h) _ _).trans ((eqToHom_unitSrc (hx e' h)
          (hy e' h)).symm.trans
        (congrArg (eqToHom ((hx e' h).trans (hy e' h).symm)).hom (entryLegs_unit_src h (hx e' h) _
            _).symm))

/-- The entries in the trivial representation are scalars. -/
theorem entry_trivial (hLL : Covers LL) (e : S)
    (φ : Module.Dual ℂ⟦X⟧ (trivial Λ B α).M) (v : (trivial Λ B α).M) :
    entry hLL e (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = algebraMap ℂ⟦X⟧ _ (φ v) := by
  let x : S → HadicWeightRep Λ B α := 𝟙_ (S → HadicWeightRep Λ B α)
  have hx : SingleAt x e := fun _ _ => rfl
  have hu : entryLegs x e ((dualUnit (Λ := Λ) (B := B) (α := α)).hom (1 : ℂ⟦X⟧)) (1 : ℂ⟦X⟧) =
      legUnit := funext fun ⟨e', b⟩ => by
    by_cases h : e' = e
    · subst h
      cases b
      · exact entryLegs_src (x := x) e' _ _
      · exact entryLegs_tgt (x := x) e' _ _
    · cases b
      · exact entryLegs_unit_src (x := x) h rfl _ _
      · exact entryLegs_unit_tgt (x := x) h rfl _ _
  let du := (dualUnit (Λ := Λ) (B := B) (α := α)).hom (1 : ℂ⟦X⟧)
  let u : (trivial Λ B α).M := (1 : ℂ⟦X⟧)
  let r : ℂ⟦X⟧ := v
  let c : ℂ⟦X⟧ := φ u
  have hφ : φ = c • du := LinearMap.ext_ring (by
    change φ u = φ u * (1 * 1)
    rw [mul_one, mul_one])
  have hv : v = r • u := (mul_one r).symm
  have h1 : entry hLL e (trivial Λ B α) (du ⊗ₜ[ℂ⟦X⟧] u) = 1 :=
    (LinearMap.congr_fun (entry_eq_entryAt hLL hx) _).trans
      ((congrArg (cls LL x) hu).trans (cls_one LL))
  have hval : φ v = r * c := (congrArg φ hv).trans (map_smul φ r u)
  rw [hval]
  calc entry hLL e (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v)
      = entry hLL e (trivial Λ B α) ((c • du) ⊗ₜ[ℂ⟦X⟧] (r • u)) :=
        congrArg₂ (fun a b => entry hLL e (trivial Λ B α) (a ⊗ₜ[ℂ⟦X⟧] b)) hφ hv
    _ = algebraMap ℂ⟦X⟧ _ (r * c) := by
        rw [TensorProduct.smul_tmul_smul, map_smul, h1, Algebra.algebraMap_eq_smul_one, mul_comm]

/-- The product of an entry of `e` and one of `f`. -/
def entryMul (hLL : Covers LL) (e f : S) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] Model (Λ := Λ) (B := B) (α := α) LL :=
  TensorProduct.lift ((LinearMap.mul ℂ⟦X⟧ _).compl₁₂ (entry hLL e W) (entry hLL f W'))

/-- After the crossings the product of two entries is the class of the product leg by leg. -/
theorem entryMul_crossings (hLL : Covers LL) {e f : S} {x y : S → HadicWeightRep Λ B α}
    (hx : SingleAt x e) (hy : SingleAt y f) (φ : (dual (x e)).M) (v : (x e).M)
    (ψ : (dual (y f)).M) (w : (y f).M) :
    entryMul hLL e f (x e) (y f) (crossingsOp (x e) (y f) (restrictTo e f (graphCrossings LL))
        ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
      cls LL (x ⊗ y) fun p => legNormal (dg x) (dg y) p (entryLegs x e φ v p)
        (entryLegs y f ψ w p) := by
  have hpair : entryMul hLL e f (x e) (y f) = entryPairing (bilin_clsMul hLL x y) e f :=
    TensorProduct.ext_fourfold' fun φ v ψ w => by
      change entry hLL e (x e) (φ ⊗ₜ[ℂ⟦X⟧] v) * entry hLL f (y f) (ψ ⊗ₜ[ℂ⟦X⟧] w) = _
      rw [entry_eq_entryAt hLL hx, entry_eq_entryAt hLL hy]
      rfl
  have h := LinearMap.congr_fun (entryPairing_pullList (bilin_clsMul hLL x y) hx hy
    (graphCrossings LL)) ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  rw [LinearMap.comp_apply, ← hpair, entryPairing_tmul] at h
  rw [← h]
  exact congrFun (congrFun (pullList_clsMul hLL x y) _) _

/-- The product of two entries of one edge, after the crossings, is an entry in the tensor
product. -/
theorem entry_mul_self (hLL : Covers LL) (e : S) (W W' : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    entryMul hLL e e W W' (crossingsOp W W' (restrictTo e e (graphCrossings LL))
        ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
      entry hLL e (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧]
          (v ⊗ₜ[ℂ⟦X⟧] w)) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, SingleAt x e ∧ x e = W :=
    ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, SingleAt y e ∧ y e = W' :=
    ⟨_, singleAt_singleFam e W', singleFam_self e W'⟩
  obtain ⟨z, hz, hze⟩ : ∃ z, SingleAt z e ∧ z e = x e ⊗ y e :=
    ⟨_, singleAt_singleFam e _, singleFam_self e _⟩
  refine (entryMul_crossings hLL hx hy φ v ψ w).trans
    (Eq.trans ?_ (entry_tmul hLL hz hze _ _).symm)
  let F : x ⊗ y ⟶ z := fun e' =>
    if h : e' = e then (by subst h; exact eqToHom hze.symm)
    else unitMul (hx e' h) (hy e' h) (hz e' h)
  have hF : F e = eqToHom hze.symm := dif_pos rfl
  refine cls_hom LL F (fun e' => ?_) fun e' => ?_
  · by_cases h : e' = e
    · subst h
      rw [hF, dualHom_eqToHom]
      refine Eq.trans ?_ (congrArg (eqToHom (congrArg dual hze)).hom
        (entryLegs_tgt (x := z) e' _ _)).symm
      refine Eq.trans ?_ (eqToHom_cancel (congrArg dual hze.symm) (congrArg dual hze) _).symm
      exact congrArg₂ (fun a b => dualTensorMap (x e') (y e') (b ⊗ₜ[ℂ⟦X⟧] a))
        (entryLegs_tgt e' φ v) (entryLegs_tgt e' ψ w)
    · rw [show F e' = unitMul (hx e' h) (hy e' h) (hz e' h) from dif_neg h]
      exact (congrArg₂ (fun a b => dualTensorMap (x e') (y e') (b ⊗ₜ[ℂ⟦X⟧] a))
        (entryLegs_unit_tgt h (hx e' h) φ v) (entryLegs_unit_tgt h (hy e' h) ψ w)).trans
          ((dualHom_unitMul (hx e' h) (hy e' h) (hz e' h)).trans
            (congrArg (dualHom _).hom (entryLegs_unit_tgt h (hz e' h) _ _).symm))
  · by_cases h : e' = e
    · subst h
      rw [hF]
      refine (entryLegs_src (x := z) e' _ _).trans (congrArg (eqToHom hze.symm).hom ?_)
      exact (congrArg₂ (fun (a : (x e').M) (b : (y e').M) => a ⊗ₜ[ℂ⟦X⟧] b) (entryLegs_src e' φ v)
        (entryLegs_src e' ψ w)).symm
    · rw [show F e' = unitMul (hx e' h) (hy e' h) (hz e' h) from dif_neg h]
      exact (entryLegs_unit_src h (hz e' h) _ _).trans
        ((unitMul_unitSrc (hx e' h) (hy e' h) (hz e' h)).trans
          (congrArg (unitMul (hx e' h) (hy e' h) (hz e' h)).hom
            (congrArg₂ (fun (a : (x e').M) (b : (y e').M) =>
                a ⊗ₜ[ℂ⟦X⟧] b) (entryLegs_unit_src h (hx e' h) φ v)
              (entryLegs_unit_src h (hy e' h) ψ w)).symm))

/-- Entries of two different edges exchange after their crossings. -/
theorem entry_exchange (hLL : Covers LL) {e f : S} (hef : e ≠ f)
    (W W' : HadicWeightRep Λ B α) :
    entryMul hLL e f W W' ∘ₗ crossingsOp W W' (restrictTo e f (graphCrossings LL)) =
      entryMul hLL f e W' W ∘ₗ crossingsOp W' W (restrictTo f e (graphCrossings LL)) ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ _ _).toLinearMap := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, SingleAt x e ∧ x e = W :=
    ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, SingleAt y f ∧ y f = W' :=
    ⟨_, singleAt_singleFam f W', singleFam_self f W'⟩
  refine TensorProduct.ext_fourfold' fun φ v ψ w => ?_
  refine (entryMul_crossings hLL hx hy φ v ψ w).trans
    (Eq.trans ?_ (entryMul_crossings hLL hy hx ψ w φ v).symm)
  refine cls_normal_comm LL (fun e' => ?_) _ _
  by_cases h : e' = e
  · exact Or.inr (hy e' (h ▸ hef))
  · exact Or.inl (hx e' h)

end FockRoslyModel

/-
Families of legs with all but those of one edge at the unit.
-/
import Canon.Lemmas.FockRosly.ModelClass

/-!
# Families of legs supported at one edge

* `unitLegs`: the units of the legs at unit objects.
* `entryLegs x e φ v`: `φ` and `v` at the edge `e`, units elsewhere.
* `entryPairing`, `entryPairing_pullList`: a function linear in each leg read on two entries;
  crossings that do not join the two edges drop out.
* `cls_hom`, `cls_normal_comm`: comparison of classes at different families.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct Function

open Combinatorics.CiliatedGraph (crossingOp legCrossing EntrySpace)

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Cast

variable {U U' : HadicWeightRep Λ B α}

/-- Equal objects have equal duals, compatibly with transport. -/
theorem dualHom_eqToHom (h : U = U') :
    dualHom (eqToHom h) = eqToHom (congrArg dual h.symm) := by
  subst h
  exact Hom.ext (LinearMap.ext fun _ => rfl)

/-- The unit of the target leg at an object equal to the unit. -/
def unitTgt (h : U = 𝟙_ (HadicWeightRep Λ B α)) : (dual U).M :=
  (eqToHom (congrArg dual h.symm)).hom ((dualUnit (Λ := Λ) (B := B) (α := α)).hom (1 : ℂ⟦X⟧))

/-- The unit of the source leg at an object equal to the unit. -/
def unitSrc (h : U = 𝟙_ (HadicWeightRep Λ B α)) : U.M :=
  (eqToHom h.symm).hom (1 : ℂ⟦X⟧)

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The dual of the unit crosses trivially. -/
theorem crossingOp_dual_right (Y : HadicWeightRep Λ B α) (h : U = 𝟙_ (HadicWeightRep Λ B α)) :
    crossingOp Y (dual U) = LinearMap.id := by
  subst h
  refine TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (v : Y.M) => ?_
  have hφ : φ = (dualUnit (Λ := Λ) (B := B) (α := α)).hom (φ 1) :=
    LinearMap.ext_ring (mul_one (φ 1)).symm
  have hn := congrArg (fun f : Y ⊗ 𝟙_ (HadicWeightRep Λ B α) ⟶ dual (𝟙_ _) ⊗ Y =>
    f.hom (v ⊗ₜ[ℂ⟦X⟧] φ 1))
    (BraidedCategory.braiding_naturality_right Y (dualUnit (Λ := Λ) (B := B) (α := α)))
  have hu := LinearMap.congr_fun (crossingOp_unit_right Y) ((φ 1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v)
  rw [hφ]
  refine hn.trans ?_
  exact (congrArg (TensorProduct.map (dualUnit (Λ := Λ) (B := B) (α := α)).hom LinearMap.id)
    hu).trans rfl

/-- The dual of the unit crosses trivially over every factor. -/
theorem crossingOp_dual_left (Y : HadicWeightRep Λ B α) (h : U = 𝟙_ (HadicWeightRep Λ B α)) :
    crossingOp (dual U) Y = LinearMap.id := by
  subst h
  refine TensorProduct.ext' fun (v : Y.M) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) => ?_
  have hφ : φ = (dualUnit (Λ := Λ) (B := B) (α := α)).hom (φ 1) :=
    LinearMap.ext_ring (mul_one (φ 1)).symm
  have hn := congrArg (fun f : 𝟙_ (HadicWeightRep Λ B α) ⊗ Y ⟶ Y ⊗ dual (𝟙_ _) =>
    f.hom ((φ 1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v))
    (BraidedCategory.braiding_naturality_left (dualUnit (Λ := Λ) (B := B) (α := α)) Y)
  have hu := LinearMap.congr_fun (crossingOp_unit_left Y) (v ⊗ₜ[ℂ⟦X⟧] (φ 1 : ℂ⟦X⟧))
  rw [hφ]
  refine hn.trans ?_
  exact (congrArg (TensorProduct.map LinearMap.id (dualUnit (Λ := Λ) (B := B) (α := α)).hom)
    hu).trans rfl

/-- An object equal to the unit crosses trivially. -/
theorem crossingOp_eq_unit_right (Y : HadicWeightRep Λ B α) (h : U = 𝟙_ (HadicWeightRep Λ B α)) :
    crossingOp Y U = LinearMap.id := by
  subst h
  exact crossingOp_unit_right Y

/-- An object equal to the unit crosses trivially over every factor. -/
theorem crossingOp_eq_unit_left (Y : HadicWeightRep Λ B α) (h : U = 𝟙_ (HadicWeightRep Λ B α)) :
    crossingOp U Y = LinearMap.id := by
  subst h
  exact crossingOp_unit_left Y

end Cast

variable {S : Type} [BraidedCategory (HadicWeightRep Λ B α)]
  {x y : S → HadicWeightRep Λ B α}

/-- All objects of the family but that of `e` are the unit. -/
def SingleAt (x : S → HadicWeightRep Λ B α) (e : S) : Prop :=
  ∀ e', e' ≠ e → x e' = 𝟙_ (HadicWeightRep Λ B α)

open Classical in
/-- The units of the legs at unit objects, and zero at the others. -/
def unitLegs (x : S → HadicWeightRep Λ B α) : ∀ p, Leg (dg x) p
  | (e, true) => if h : x e = 𝟙_ (HadicWeightRep Λ B α) then (unitTgt h : (dual (x e)).M) else 0
  | (e, false) => if h : x e = 𝟙_ (HadicWeightRep Λ B α) then (unitSrc h : (x e).M) else 0

theorem unitLegs_tgt {e : S} (h : x e = 𝟙_ (HadicWeightRep Λ B α)) :
    unitLegs x (e, true) = unitTgt h :=
  dif_pos h

theorem unitLegs_src {e : S} (h : x e = 𝟙_ (HadicWeightRep Λ B α)) :
    unitLegs x (e, false) = unitSrc h :=
  dif_pos h

/-- A morphism of families compares two classes whose legs it carries into each other. -/
theorem cls_hom (LL : List (List (S × Bool))) (f : x ⟶ y) {a : ∀ p, Leg (dg x) p}
    {b : ∀ p, Leg (dg y) p} (ht : ∀ e, a (e, true) = (dualHom (f e)).hom (b (e, true)))
    (hs : ∀ e, b (e, false) = (f e).hom (a (e, false))) : cls LL x a = cls LL y b :=
  cls_rel LL f (fun p => match p with
      | (e, true) => b (e, true)
      | (e, false) => a (e, false))
    (fun p => match p with
      | (e, true) => ht e
      | (_, false) => rfl)
    (fun p => match p with
      | (_, true) => rfl
      | (e, false) => hs e)

/-- Products leg by leg in the two orders agree where one of the two factors is the unit. -/
theorem cls_normal_comm (LL : List (List (S × Bool)))
    (h : ∀ e, x e = 𝟙_ (HadicWeightRep Λ B α) ∨ y e = 𝟙_ (HadicWeightRep Λ B α))
    (a : ∀ p, Leg (dg x) p) (b : ∀ p, Leg (dg y) p) :
    cls LL (x ⊗ y) (fun p => legNormal (dg x) (dg y) p (a p) (b p)) =
      cls LL (y ⊗ x) (fun p => legNormal (dg y) (dg x) p (b p) (a p)) := by
  have hflip : ∀ e (u : (x e).M) (v : (y e).M),
      (β_ (x e) (y e)).hom.hom (u ⊗ₜ[ℂ⟦X⟧] v) = v ⊗ₜ[ℂ⟦X⟧] u := fun e u v => by
    have hc : crossingOp (x e) (y e) = LinearMap.id := by
      obtain h | h := h e
      · exact crossingOp_eq_unit_left _ h
      · exact crossingOp_eq_unit_right _ h
    exact LinearMap.congr_fun hc (v ⊗ₜ[ℂ⟦X⟧] u)
  refine cls_hom LL (fun e => (β_ (x e) (y e)).hom : x ⊗ y ⟶ y ⊗ x) (fun e => ?_)
    fun e => (hflip e _ _).symm
  refine TensorProduct.ext' fun (u : (x e).M) (v : (y e).M) => ?_
  refine Eq.trans ?_ (congrArg (dualTensorMap (y e) (x e) (a (e, true) ⊗ₜ[ℂ⟦X⟧] b (e, true)))
    (hflip e u v)).symm
  exact mul_comm _ _

variable [DecidableEq S]

/-- The forms `φ` and vectors `v` at the edge `e`, units elsewhere. -/
def entryLegs (x : S → HadicWeightRep Λ B α) (e : S) (φ : Leg (dg x) (e, true)) (v : Leg (dg x) (e,
    false)) :
    ∀ p, Leg (dg x) p :=
  update (update (unitLegs x) (e, true) φ) (e, false) v

theorem entryLegs_tgt (e : S) (φ : Leg (dg x) (e, true)) (v : Leg (dg x) (e, false)) :
    entryLegs x e φ v (e, true) = φ := by
  rw [entryLegs, update_of_ne (by simp), update_self]

theorem entryLegs_src (e : S) (φ : Leg (dg x) (e, true)) (v : Leg (dg x) (e, false)) :
    entryLegs x e φ v (e, false) = v := by
  rw [entryLegs, update_self]

theorem entryLegs_of_ne {e : S} {p : S × Bool} (h : p.1 ≠ e) (φ : Leg (dg x) (e,
    true)) (v : Leg (dg x) (e, false)) :
    entryLegs x e φ v p = unitLegs x p := by
  rw [entryLegs, update_of_ne (fun h' => h (by rw [h'])), update_of_ne (fun h' => h (by rw [h']))]

theorem update_entryLegs_tgt (e : S) (φ u : Leg (dg x) (e, true)) (v : Leg (dg x) (e, false)) :
    update (entryLegs x e φ v) (e, true) u = entryLegs x e u v := by
  rw [entryLegs, update_comm (by simp), update_idem, entryLegs]

theorem update_entryLegs_src (e : S) (φ : Leg (dg x) (e, true)) (v u : Leg (dg x) (e, false)) :
    update (entryLegs x e φ v) (e, false) u = entryLegs x e φ u := by
  rw [entryLegs, update_idem, entryLegs]

variable {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
  {Θ : (∀ p, Leg (dg x) p) → (∀ p, Leg (dg y) p) → P}

theorem Bilin.linear_left_tgt (hΘ : Bilin Θ) (e : S) (b : ∀ p, Leg (dg y) p)
    (v : Leg (dg x) (e, false)) : IsLinearMap ℂ⟦X⟧ fun u => Θ (entryLegs x e u v) b := by
  have h := hΘ.1 (e, true) b (entryLegs x e 0 v)
  rwa [funext fun u => congrArg (Θ · b) (update_entryLegs_tgt (x := x) e 0 u v)] at h

theorem Bilin.linear_left_src (hΘ : Bilin Θ) (e : S) (b : ∀ p, Leg (dg y) p)
    (φ : Leg (dg x) (e, true)) : IsLinearMap ℂ⟦X⟧ fun u => Θ (entryLegs x e φ u) b := by
  have h := hΘ.1 (e, false) b (entryLegs x e φ 0)
  rwa [funext fun u => congrArg (Θ · b) (update_entryLegs_src (x := x) e φ 0 u)] at h

theorem Bilin.linear_right_tgt (hΘ : Bilin Θ) (f : S) (a : ∀ p, Leg (dg x) p)
    (v : Leg (dg y) (f, false)) : IsLinearMap ℂ⟦X⟧ fun u => Θ a (entryLegs y f u v) := by
  have h := hΘ.2 (f, true) a (entryLegs y f 0 v)
  rwa [funext fun u => congrArg (Θ a) (update_entryLegs_tgt (x := y) f 0 u v)] at h

theorem Bilin.linear_right_src (hΘ : Bilin Θ) (f : S) (a : ∀ p, Leg (dg x) p)
    (φ : Leg (dg y) (f, true)) : IsLinearMap ℂ⟦X⟧ fun u => Θ a (entryLegs y f φ u) := by
  have h := hΘ.2 (f, false) a (entryLegs y f φ 0)
  rwa [funext fun u => congrArg (Θ a) (update_entryLegs_src (x := y) f φ 0 u)] at h

/-- A function linear in each leg, on an entry of the first family and fixed legs of the
second. -/
def entryPairingLeft (hΘ : Bilin Θ) (e : S) (b : ∀ p, Leg (dg y) p) :
    EntrySpace (x e) →ₗ[ℂ⟦X⟧] P :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ⟦X⟧ (fun φ v => Θ (entryLegs x e φ v) b)
    (fun φ φ' v => (hΘ.linear_left_tgt e b v).map_add φ φ')
    (fun r φ v => (hΘ.linear_left_tgt e b v).map_smul r φ)
    (fun φ v v' => (hΘ.linear_left_src e b φ).map_add v v')
    (fun r φ v => (hΘ.linear_left_src e b φ).map_smul r v)

/-- A function linear in each leg, on two entries. -/
def entryPairing (hΘ : Bilin Θ) (e f : S) :
    EntrySpace (x e) ⊗[ℂ⟦X⟧] EntrySpace (y f) →ₗ[ℂ⟦X⟧] P :=
  TensorProduct.lift <| LinearMap.flip <| TensorProduct.lift <| LinearMap.mk₂ ℂ⟦X⟧
    (fun ψ w => entryPairingLeft hΘ e (entryLegs y f ψ w))
    (fun ψ ψ' w => TensorProduct.ext' fun φ v =>
      (hΘ.linear_right_tgt f (entryLegs x e φ v) w).map_add ψ ψ')
    (fun r ψ w => TensorProduct.ext' fun φ v =>
      (hΘ.linear_right_tgt f (entryLegs x e φ v) w).map_smul r ψ)
    (fun ψ w w' => TensorProduct.ext' fun φ v =>
      (hΘ.linear_right_src f (entryLegs x e φ v) ψ).map_add w w')
    (fun r ψ w => TensorProduct.ext' fun φ v =>
      (hΘ.linear_right_src f (entryLegs x e φ v) ψ).map_smul r w)

@[simp]
theorem entryPairing_tmul (hΘ : Bilin Θ) (e f : S) (φ : (dual (x e)).M) (v : (x e).M)
    (ψ : (dual (y f)).M) (w : (y f).M) :
    entryPairing hΘ e f ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
      Θ (entryLegs x e φ v) (entryLegs y f ψ w) :=
  rfl

/-- A crossing at a unit leg drops out. -/
theorem crossPull_trivial (hΘ : Bilin Θ) {c : (S × Bool) × (S × Bool)}
    (hc : x c.1.1 = 𝟙_ (HadicWeightRep Λ B α) ∨ y c.2.1 = 𝟙_ (HadicWeightRep Λ B α))
    (a : ∀ p, Leg (dg x) p) (b : ∀ p, Leg (dg y) p) : crossPull c Θ a b = Θ a b := by
  obtain ⟨⟨e, s⟩, ⟨f, t⟩⟩ := c
  have hop : crossingOp ((leg (f, t)).obj (dg y)) ((leg (e, s)).obj (dg x)) = LinearMap.id := by
    obtain h | h := hc
    · cases s
      · exact crossingOp_eq_unit_right _ h
      · exact crossingOp_dual_right _ h
    · cases t
      · exact crossingOp_eq_unit_left _ h
      · exact crossingOp_dual_left _ h
  let F : Leg (dg x) (e, s) ⊗[ℂ⟦X⟧] Leg (dg y) (f, t) →ₗ[ℂ⟦X⟧] P :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ⟦X⟧
      (fun u v => Θ (update a (e, s) u) (update b (f, t) v))
      (fun u u' v => (hΘ.1 (e, s) _ a).map_add u u') (fun r u v => (hΘ.1 (e, s) _ a).map_smul r u)
      (fun u v v' => (hΘ.2 (f, t) _ b).map_add v v') (fun r u v => (hΘ.2 (f, t) _ b).map_smul r v)
  rw [crossPull_eq F (fun u v => rfl), hop]
  change Θ (update a (e, s) (a (e, s))) (update b (f, t) (b (f, t))) = _
  rw [update_eq_self, update_eq_self]

/-- The crossing of two legs of two entries acts as the crossing on the entries. -/
theorem entryPairing_crossPull (hΘ : Bilin Θ) (e f : S) (s t : Bool) :
    entryPairing (hΘ.crossPull ((e, s), (f, t))) e f =
      entryPairing hΘ e f ∘ₗ legCrossing (x e) (y f) s t := by
  refine TensorProduct.ext_fourfold' fun φ v ψ w => ?_
  rw [entryPairing_tmul]
  cases s <;> cases t
  · refine (crossPull_eq (entryPairing hΘ e f ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ _ _ (φ ⊗ₜ[ℂ⟦X⟧] ψ) :
        (x e).M ⊗[ℂ⟦X⟧] (y f).M →ₗ[ℂ⟦X⟧] P) fun u u' => ?_).trans ?_
    · exact congrArg₂ Θ (update_entryLegs_src e φ v u) (update_entryLegs_src f ψ w u')
    · exact (congrArg (fun z => (entryPairing hΘ e f ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ _ _ (φ ⊗ₜ[ℂ⟦X⟧] ψ) :
        (x e).M ⊗[ℂ⟦X⟧] (y f).M →ₗ[ℂ⟦X⟧] P) (crossingOp _ _ z))
          (congrArg₂ (fun (p : (x e).M) (q : (y f).M) => p ⊗ₜ[ℂ⟦X⟧] q)
            (entryLegs_src e φ v) (entryLegs_src f ψ w))).trans rfl
  · refine (crossPull_eq (entryPairing hΘ e f ∘ₗ
      (TensorProduct.congr (TensorProduct.comm ℂ⟦X⟧ (dual (x e)).M (x e).M)
        (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace (y f))) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ _ _).flip (φ ⊗ₜ[ℂ⟦X⟧] w) :
        (x e).M ⊗[ℂ⟦X⟧] (dual (y f)).M →ₗ[ℂ⟦X⟧] P) fun u u' => ?_).trans ?_
    · exact congrArg₂ Θ (update_entryLegs_src e φ v u) (update_entryLegs_tgt f ψ u' w)
    · exact (congrArg (fun z => (entryPairing hΘ e f ∘ₗ
      (TensorProduct.congr (TensorProduct.comm ℂ⟦X⟧ (dual (x e)).M (x e).M)
        (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace (y f))) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ _ _).flip (φ ⊗ₜ[ℂ⟦X⟧] w) :
        (x e).M ⊗[ℂ⟦X⟧] (dual (y f)).M →ₗ[ℂ⟦X⟧] P) (crossingOp _ _ z))
          (congrArg₂ (fun (p : (x e).M) (q : (dual (y f)).M) => p ⊗ₜ[ℂ⟦X⟧] q)
            (entryLegs_src e φ v) (entryLegs_tgt f ψ w))).trans rfl
  · refine (crossPull_eq (entryPairing hΘ e f ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace (x e)))
        (TensorProduct.comm ℂ⟦X⟧ (dual (y f)).M (y f).M) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ _ _).flip (v ⊗ₜ[ℂ⟦X⟧] ψ) :
        (dual (x e)).M ⊗[ℂ⟦X⟧] (y f).M →ₗ[ℂ⟦X⟧] P) fun u u' => ?_).trans ?_
    · exact congrArg₂ Θ (update_entryLegs_tgt e φ u v) (update_entryLegs_src f ψ w u')
    · exact (congrArg (fun z => (entryPairing hΘ e f ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace (x e)))
        (TensorProduct.comm ℂ⟦X⟧ (dual (y f)).M (y f).M) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ _ _).flip (v ⊗ₜ[ℂ⟦X⟧] ψ) :
        (dual (x e)).M ⊗[ℂ⟦X⟧] (y f).M →ₗ[ℂ⟦X⟧] P) (crossingOp _ _ z))
          (congrArg₂ (fun (p : (dual (x e)).M) (q : (y f).M) => p ⊗ₜ[ℂ⟦X⟧] q)
            (entryLegs_tgt e φ v) (entryLegs_src f ψ w))).trans rfl
  · refine (crossPull_eq (entryPairing hΘ e f ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ _ _).flip (v ⊗ₜ[ℂ⟦X⟧] w) :
        (dual (x e)).M ⊗[ℂ⟦X⟧] (dual (y f)).M →ₗ[ℂ⟦X⟧] P) fun u u' => ?_).trans ?_
    · exact congrArg₂ Θ (update_entryLegs_tgt e φ u v) (update_entryLegs_tgt f ψ u' w)
    · exact (congrArg (fun z => (entryPairing hΘ e f ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ _ _).flip (v ⊗ₜ[ℂ⟦X⟧] w) :
        (dual (x e)).M ⊗[ℂ⟦X⟧] (dual (y f)).M →ₗ[ℂ⟦X⟧] P) (crossingOp _ _ z))
          (congrArg₂ (fun (p : (dual (x e)).M) (q : (dual (y f)).M) => p ⊗ₜ[ℂ⟦X⟧] q)
            (entryLegs_tgt e φ v) (entryLegs_tgt f ψ w))).trans rfl

/-- The crossings of the legs of the edge `f` over those of `e`. -/
def restrictTo (e f : S) (cs : List ((S × Bool) × (S × Bool))) : List (Bool × Bool) :=
  cs.filterMap fun c => if c.1.1 = e ∧ c.2.1 = f then some (c.1.2, c.2.2) else none

/-- The operator of a list of crossings on two entries, the first acting first. -/
def crossingsOp (W W' : HadicWeightRep Λ B α) (l : List (Bool × Bool)) :
    Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :=
  (l.map fun p => legCrossing W W' p.1 p.2).reverse.prod

/-- On two entries only the crossings between the two edges count. -/
theorem entryPairing_pullList (hΘ : Bilin Θ) {e f : S} (hx : SingleAt x e) (hy : SingleAt y f) :
    ∀ cs, entryPairing (hΘ.pullList cs) e f =
      entryPairing hΘ e f ∘ₗ crossingsOp (x e) (y f) (restrictTo e f cs)
  | [] => rfl
  | ((e', s), (f', t)) :: cs => by
    have ih := entryPairing_pullList hΘ hx hy cs
    by_cases h : e' = e ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := h
      refine (entryPairing_crossPull (hΘ.pullList cs) e' f' s t).trans ?_
      have hl : restrictTo e' f' (((e', s), (f', t)) :: cs) = (s, t) :: restrictTo e' f' cs := by
        simp [restrictTo]
      rw [ih, hl]
      simp only [crossingsOp, List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_singleton]
      rfl
    · have hl : restrictTo e f (((e', s), (f', t)) :: cs) = restrictTo e f cs := by
        simp [restrictTo, h]
      rw [hl]
      refine Eq.trans ?_ ih
      refine TensorProduct.ext_fourfold' fun φ v ψ w => ?_
      refine crossPull_trivial (hΘ.pullList cs) ?_ _ _
      by_cases he : e' = e
      · exact Or.inr (hy f' fun hf => h ⟨he, hf⟩)
      · exact Or.inl (hx e' he)

end FockRoslyModel

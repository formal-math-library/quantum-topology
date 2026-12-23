import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.FurtherNotions.KFlatTuples.Stalks

/-!
# Stalks of tensor products of sheaves of modules

The stalk at a point of a tensor product of sheaves of modules is the tensor product of the stalks
over the local ring.

## Main results

* `FurtherNotions.KFlatTuples.stalkTensorMap`: the map from the tensor product of the stalks.
* `FurtherNotions.KFlatTuples.bijective_stalkTensorMap`
-/

universe u

open CategoryTheory Opposite TopologicalSpace TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FurtherNotions.KFlatTuples

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M M' N N' : X.Modules} {x : X}

/-- Germs are represented over one open. -/
theorem exists_germs (r : X.presheaf.stalk x) (a a' : stalkObj M x) (b b' : stalkObj N x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (f : Γ(X, U)) (m m' : Γ(M, U)) (n n' : Γ(N, U)),
      X.presheaf.germ U x hx f = r ∧ germ M hx m = a ∧ germ M hx m' = a' ∧ germ N hx n = b ∧
        germ N hx n' = b' := by
  obtain ⟨U₁, h₁, f, m, rfl, rfl⟩ := exists_germ_pair M r a
  obtain ⟨U₂, h₂, m', rfl⟩ := exists_germ_eq M a'
  obtain ⟨U₃, h₃, n, rfl⟩ := exists_germ_eq N b
  obtain ⟨U₄, h₄, n', rfl⟩ := exists_germ_eq N b'
  let U : X.Opens := (U₁ ⊓ U₂) ⊓ (U₃ ⊓ U₄)
  have i₁ : U ≤ U₁ := inf_le_left.trans inf_le_left
  have i₂ : U ≤ U₂ := inf_le_left.trans inf_le_right
  have i₃ : U ≤ U₃ := inf_le_right.trans inf_le_left
  have i₄ : U ≤ U₄ := inf_le_right.trans inf_le_right
  exact ⟨U, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, X.presheaf.map (homOfLE i₁).op f, M.res i₁ m, M.res i₂ m',
    N.res i₃ n, N.res i₄ n', X.presheaf.germ_res_apply (homOfLE i₁) x _ f, germ_res i₁ _ m,
    germ_res i₂ _ m', germ_res i₃ _ n, germ_res i₄ _ n'⟩

/-- The germ of a tensor product of sections depends on their germs alone. -/
theorem exists_pairing (a : stalkObj M x) (b : stalkObj N x) :
    ∃ t : stalkObj (tensorObj M N) x, ∀ (U : X.Opens) (hx : x ∈ U) (m : Γ(M, U)) (n : Γ(N, U)),
      germ M hx m = a → germ N hx n = b →
        germ (tensorObj M N) hx (tensorProductSection M N U (m ⊗ₜ n)) = t := by
  obtain ⟨U, hx, -, m, -, n, -, -, hm, -, hn, -⟩ := exists_germs 0 a 0 b 0
  refine ⟨germ _ hx (tensorProductSection M N U (m ⊗ₜ n)), fun U' hx' m' n' hm' hn' => ?_⟩
  obtain ⟨V, hV, i, j, e⟩ := exists_res_eq (hm.trans hm'.symm)
  obtain ⟨W, hW, i', j', e'⟩ := exists_res_eq (hn.trans hn'.symm)
  have hVW : x ∈ V ⊓ W := ⟨hV, hW⟩
  have l : V ⊓ W ≤ V := inf_le_left
  have r : V ⊓ W ≤ W := inf_le_right
  refine (germ_res (l.trans j) hVW _).symm.trans (Eq.trans ?_ (germ_res (l.trans i) hVW _))
  rw [res_tensorProductSection_tmul, res_tensorProductSection_tmul, ← res_res j l m', ← e,
    res_res, ← res_res i' r n, e', res_res]

/-- The germ of the tensor product of sections that represent two germs. -/
def stalkPairing (a : stalkObj M x) (b : stalkObj N x) : stalkObj (tensorObj M N) x :=
  (exists_pairing a b).choose

/-- The pairing of two germs is the germ of the tensor product of the sections. -/
theorem stalkPairing_germ {U : X.Opens} (hx : x ∈ U) (m : Γ(M, U)) (n : Γ(N, U)) :
    stalkPairing (germ M hx m) (germ N hx n) =
      germ (tensorObj M N) hx (tensorProductSection M N U (m ⊗ₜ n)) :=
  ((exists_pairing _ _).choose_spec U hx m n rfl rfl).symm

variable (M N x) in
/-- The map from the tensor product of the stalks to the stalk of the tensor product. -/
def stalkTensorMap : stalkObj M x ⊗[X.presheaf.stalk x] stalkObj N x →ₗ[X.presheaf.stalk x]
    stalkObj (tensorObj M N) x :=
  TensorProduct.lift <| LinearMap.mk₂ _ stalkPairing
    (fun a a' b => by
      obtain ⟨U, hx, -, m, m', n, -, -, rfl, rfl, rfl, -⟩ := exists_germs 0 a a' b 0
      rw [← map_add, stalkPairing_germ, stalkPairing_germ, stalkPairing_germ, add_tmul, map_add,
        map_add])
    (fun r a b => by
      obtain ⟨U, hx, f, m, -, n, -, rfl, rfl, -, rfl, -⟩ := exists_germs r a 0 b 0
      rw [← germ_smul, stalkPairing_germ, stalkPairing_germ, ← germ_smul,
        ← tensorProductSection_smul, smul_tmul'])
    (fun a b b' => by
      obtain ⟨U, hx, -, m, -, n, n', -, rfl, -, rfl, rfl⟩ := exists_germs 0 a 0 b b'
      rw [← map_add, stalkPairing_germ, stalkPairing_germ, stalkPairing_germ, tmul_add, map_add,
        map_add])
    (fun r a b => by
      obtain ⟨U, hx, f, m, -, n, -, rfl, rfl, -, rfl, -⟩ := exists_germs r a 0 b 0
      rw [← germ_smul, stalkPairing_germ, stalkPairing_germ, ← germ_smul,
        ← tensorProductSection_smul, tmul_smul])

/-- The map from the tensor product of the stalks is natural. -/
theorem stalkMap_stalkTensorMap (φ : M ⟶ M') (ψ : N ⟶ N') (a : stalkObj M x) (b : stalkObj N x) :
    stalkMap (tensorMap φ ψ) x (stalkTensorMap M N x (a ⊗ₜ b)) =
      stalkTensorMap M' N' x (stalkMap φ x a ⊗ₜ stalkMap ψ x b) := by
  obtain ⟨U, hx, -, m, -, n, -, -, rfl, -, rfl, -⟩ := exists_germs 0 a 0 b 0
  rw [stalkMap_germ, stalkMap_germ]
  refine (congrArg _ (stalkPairing_germ hx m n)).trans ((stalkMap_germ _ hx _).trans ?_)
  exact (congrArg _ (tensorMap_tensorProductSection φ ψ U m n)).trans
    (stalkPairing_germ hx _ _).symm

/-- The tensor product of the germs of sections. -/
def germTensor {U : X.Opens} (hx : x ∈ U) :
    Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) →+ stalkObj M x ⊗[X.presheaf.stalk x] stalkObj N x :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m =>
        (TensorProduct.mk (X.presheaf.stalk x) _ _ (germ M hx m)).toAddMonoidHom.comp (germ N hx))
      fun m m' => AddMonoidHom.ext fun n =>
        (congrArg (· ⊗ₜ[X.presheaf.stalk x] germ N hx n) (map_add (germ M hx) m m')).trans
          (add_tmul _ _ _))
    fun r m n => by
      change germ M hx (r • m) ⊗ₜ[X.presheaf.stalk x] germ N hx n =
        germ M hx m ⊗ₜ[X.presheaf.stalk x] germ N hx (r • n)
      rw [germ_smul, germ_smul, smul_tmul]

/-- The map from the tensor product of the stalks on germs. -/
theorem stalkTensorMap_germTensor {U : X.Opens} (hx : x ∈ U) (z : Γ(M, U) ⊗[Γ(X, U)] Γ(N, U)) :
    stalkTensorMap M N x (germTensor hx z) = germ _ hx (tensorProductSection M N U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m n => exact stalkPairing_germ hx m n

/-- The restriction of a tensor product of sections. -/
abbrev resTensor {U V : X.Opens} (h : V ≤ U) :
    Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) →+ Γ(M, V) ⊗[Γ(X, V)] Γ(N, V) :=
  ((tensorPresheaf M N).presheaf.map (homOfLE h).op).hom

/-- The tensor product of the germs of the restrictions. -/
theorem germTensor_res {U V : X.Opens} (h : V ≤ U) (hx : x ∈ V)
    (z : Γ(M, U) ⊗[Γ(X, U)] Γ(N, U)) : germTensor hx (resTensor h z) = germTensor (h hx) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m n => exact congrArg₂ (· ⊗ₜ[X.presheaf.stalk x] ·) (germ_res h hx m) (germ_res h hx n)

/-- Elements of the tensor product of the stalks come from sections over one open. -/
theorem exists_germTensor_eq (t : stalkObj M x ⊗[X.presheaf.stalk x] stalkObj N x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (z : Γ(M, U) ⊗[Γ(X, U)] Γ(N, U)), germTensor hx z = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊤, trivial, 0, map_zero _⟩
  | add s t hs ht =>
    obtain ⟨U, hU, z, rfl⟩ := hs
    obtain ⟨V, hV, w, rfl⟩ := ht
    refine ⟨U ⊓ V, ⟨hU, hV⟩, resTensor inf_le_left z + resTensor inf_le_right w, ?_⟩
    rw [map_add, germTensor_res, germTensor_res]
  | tmul a b =>
    obtain ⟨U, hx, -, m, -, n, -, -, rfl, -, rfl, -⟩ := exists_germs 0 a 0 b 0
    exact ⟨U, hx, m ⊗ₜ n, rfl⟩

variable (M N x) in
/-- **The stalk of a tensor product is the tensor product of the stalks.** -/
theorem bijective_stalkTensorMap : Function.Bijective (stalkTensorMap M N x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
  · obtain ⟨U, hx, z, rfl⟩ := exists_germTensor_eq t
    rw [stalkTensorMap_germTensor, ← map_zero (germ _ hx)] at ht
    obtain ⟨V, hV, i, _, e⟩ := exists_res_eq ht
    obtain ⟨W, j, hj, hW⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (tensorPresheaf M N).presheaf)
      (resTensor i z) 0 ((res_sheafificationSection (tensorPresheaf M N) i z).symm.trans
        (e.trans ((map_zero _).trans (map_zero _).symm))) x hV
    refine (germTensor_res i hV z).symm.trans ((germTensor_res j.le hW _).symm.trans ?_)
    exact (congrArg (germTensor hW) (hj.trans (map_zero _))).trans (map_zero _)
  · obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq (tensorObj M N) y
    obtain ⟨V, i, ⟨z, hz⟩, hV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (tensorPresheaf M N).presheaf)
      (U := op U) s x hx
    exact ⟨germTensor hV z, (stalkTensorMap_germTensor hV z).trans
      ((congrArg (germ _ hV) hz).trans (germ_res i.le hV s))⟩

end FurtherNotions.KFlatTuples

end

import Canon.Algebra.PDG.Induction
import Canon.Lemmas.Links3.PDG.BimoduleExamples
import Canon.Lemmas.PDG.Box.Cone
import Canon.Published3.PDG.BimoduleHom
import Canon.Published3.PDG.BimoduleTensor
import Canon.Published3.PDG.TensorFunctor

/-!
# The functors of some p-DG bimodules

For the bimodule `A` along a unital morphism `φ : B → A` of p-DG algebras the hom functor is the
restriction along `φ` and the tensor functor is `A ⊗_B -`.  For a p-DG module as a bimodule over the
ground field the tensor functor is the tensor product with p-complexes.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published3.PDG.Bimodule

open _root_.PDG

universe u

section Hom

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

variable (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1)

/-- The evaluation at `1` of the maps out of `A`. -/
def evalOne (M : Mod A) : (along φ h).hom M ⟶ M.restrict φ where
  toLinearMap :=
    { toFun := fun f => ⟨f.1 (1 : A.carrier), by
        rw [Mod.mem_cut, h]
        exact one_smul A.carrier _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun b f => Subtype.ext <| by
        show f.1 ((1 : A.carrier) * φ.toNonUnitalAlgHom b) =
          φ.toNonUnitalAlgHom b • f.1 (1 : A.carrier)
        rw [one_mul]
        refine Eq.trans ?_ (f.1.map_smul (φ.toNonUnitalAlgHom b) (1 : A.carrier))
        exact congrArg f.1 (mul_one (φ.toNonUnitalAlgHom b)).symm }
  map_mem i f hf := by
    have := hf 0 (1 : A.carrier) A.isPDGAlgebra.graded.one_mem
    rwa [zero_add] at this
  map_d f := Subtype.ext <| by
    have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
    show M.d (f.1 (1 : A.carrier)) - f.1 (A.d 1) = M.d (f.1 (1 : A.carrier))
    rw [h1]
    exact (congrArg (M.d (f.1 (1 : A.carrier)) - ·) (map_zero f.1)).trans (sub_zero _)

omit [Fact p.Prime] [CharP k p] in
/-- The map `a ↦ a m` is a finite sum of homogeneous maps. -/
theorem toSpanSingleton_mem {M : Mod A} (m : M.carrier) :
    (LinearMap.toSpanSingleton A.carrier M.carrier m :
      (Mod.regular A).carrier →ₗ[A.carrier] M.carrier) ∈ gradedHom (Mod.regular A) M := by
  induction m using M.isInternal.induction_on with
  | zero => rw [LinearMap.toSpanSingleton_zero]; exact zero_mem _
  | add m n hm hn => rw [LinearMap.toSpanSingleton_add]; exact add_mem hm hn
  | mem i m hm =>
    exact le_iSup (mapsOfDegree (Mod.regular A) M) i fun j a ha => M.smul_mem ha hm

/-- The hom functor of the bimodule `A` along `φ : B → A` is the restriction along `φ`. -/
def homFunctorAlongIso : (along φ h).homFunctor ≅ restrictMod φ :=
  NatIso.ofComponents (fun M => @asIso _ _ _ _ (evalOne φ h M) <| Mod.isIso_of_bijective _
    ⟨fun _ _ hfg => Subtype.ext (LinearMap.ext_ring (congrArg Subtype.val hfg)), fun m =>
      ⟨⟨_, toSpanSingleton_mem m.1⟩, Subtype.ext (one_smul A.carrier m.1)⟩⟩) fun _ => rfl

end Hom

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The tensor functor of the bimodule `A` along `φ : B → A` is `A ⊗_B -`. -/
def tensorFunctorAlongIso (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) :
    (along φ h).tensorFunctor ≅ inductionTensor φ :=
  NatIso.ofComponents (fun N =>
    { hom := ⟨(LinearMap.id : (N.induce φ).carrier →ₗ[A.carrier] (N.induce φ).carrier),
        fun _ _ h => h, fun _ => rfl⟩
      inv := ⟨(LinearMap.id : (N.induce φ).carrier →ₗ[A.carrier] (N.induce φ).carrier),
        fun _ _ h => h, fun _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

omit [CharP k p] in
/-- Over the ground field there are no relations. -/
theorem relations_ofMod (M : Mod A) (V : Mod (ground k p δ)) :
    (ofMod M).relations V = ⊥ := Submodule.span_eq_bot.2 <| by
  rintro _ ⟨x, c, v, rfl⟩
  have h : c • v = (show k from c) • v := by
    refine Eq.trans ?_ ((smul_assoc (show k from c) (1 : (ground k p δ).carrier) v).trans
      (congrArg ((show k from c) • ·) (one_smul _ v)))
    exact congrArg (· • v) (mul_one (show k from c)).symm
  have h' : ((show k from c) • (show M.carrier from x)) ⊗ₜ[k] v =
    (show M.carrier from x) ⊗ₜ[k] ((show k from c) • v) := smul_tmul _ _ _
  rw [h, sub_eq_zero]
  exact h'

/-- The projection of `M ⊗ V` onto the tensor product over the ground field. -/
def tensorOfModHom (M : Mod A) (V : Mod (ground k p δ)) :
    Published3.PDG.tensor M V ⟶ (ofMod M).tensor V :=
  ⟨((ofMod M).relations V).mkQ, fun _ t ht => ⟨t, ht, rfl⟩, fun _ => rfl⟩

/-- Over the ground field the tensor functor is `V ↦ M ⊗ V`. -/
def tensorFunctorOfModIso (M : Mod A) :
    (ofMod M).tensorFunctor ≅ Published3.PDG.tensorFunctor.obj M :=
  (NatIso.ofComponents (fun V => @asIso _ _ _ _ (tensorOfModHom M V) <| Mod.isIso_of_bijective _
    ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (relations_ofMod M V)),
      Submodule.mkQ_surjective _⟩) fun _ => rfl :
    Published3.PDG.tensorFunctor.obj M ≅ (ofMod M).tensorFunctor).symm

end Published3.PDG.Bimodule

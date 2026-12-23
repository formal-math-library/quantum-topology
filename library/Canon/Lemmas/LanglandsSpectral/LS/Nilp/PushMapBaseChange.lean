import Canon.Lemmas.LanglandsSpectral.LS.Nilp.PushedTorsors
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Induced

/-!
# Base change of maps along families of homomorphisms

A map of torsors makes its target the base change of its source, so maps out of the source along a
family of homomorphisms extend to the target. At the classical points this restricts a natural
family of maps of local systems to other parameters.

## Main results

* `HopfAlgebra.AffineTorsor.HomOver.exists_extend`: maps extend.
* `LanglandsStatement.PushMap.exists_baseChange`: natural families extend.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry DeRhamCrystal TensorProduct WithConv

namespace HopfAlgebra.AffineTorsor

variable {k H' H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {D D₀ D₁ : Type u} [CommRing D] [Algebra k D] [CommRing D₀] [Algebra k D₀]
  [CommRing D₁] [Algebra k D₁] {ψ : D₀ →ₐ[k] D₁} {U₀ : AffineTorsor k H D₀}
  {U₁ : AffineTorsor k H D₁}

/-- Points of the source of a map of torsors and of the base of its target give points of the
target. -/
theorem Hom.exists_point (f : Hom ψ U₀ U₁) {T : Type u} [CommRing T] [Algebra k T]
    (b : D₁ →ₐ[k] T) (u : U₀.A →ₐ[k] T) (h : ∀ a, u (algebraMap D₀ U₀.A a) = b (ψ a)) :
    ∃ e : U₁.A →ₐ[k] T, (∀ a, e (algebraMap D₁ U₁.A a) = b a) ∧ e.comp f.toAlgHom = u := by
  let _ : Algebra D₀ D₁ := ψ.toAlgebra
  have : IsScalarTower k D₀ D₁ := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  obtain ⟨e₀, he₀, -⟩ := (U₀.baseChangeHom ψ).existsUnique_extend (χ := AlgHom.id k D₁) (χ' := ψ)
    (fun _ => rfl) f
  obtain ⟨w, hw, hw'⟩ := exists_point_tensor (D := D₀) b u fun a => (h a).symm
  have hid : ∀ b : D₁, AlgHom.id k D₁ b = b := fun _ => rfl
  refine ⟨w.comp (e₀.inv hid).toAlgHom, fun a => ?_, AlgHom.ext fun a => ?_⟩
  · refine (congrArg w ((e₀.inv hid).map_algebraMap a)).trans (Eq.trans ?_ (hw a))
    refine congrArg w ?_
    change algebraMap D₁ (D₁ ⊗[D₀] U₀.A) a = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  · refine Eq.trans (congrArg w ?_) (hw' a)
    exact (congrArg (e₀.inv hid).toAlgHom (DFunLike.congr_fun he₀ a).symm).trans
      (Hom.inv_apply_apply hid e₀ _)

/-- Maps along a family of homomorphisms extend along maps of torsors. -/
theorem HomOver.exists_extend {χ : HomFamily k H' H D} {φ : D₀ →ₐ[k] D} {Q : AffineTorsor k H' D}
    (r : HomOver χ φ U₀ Q) (f : Hom ψ U₀ U₁) {φ' : D₁ →ₐ[k] D} (hφ : ∀ b, φ b = φ' (ψ b)) :
    ∃ r' : HomOver χ φ' U₁ Q, r'.toAlgHom.comp f.toAlgHom = r.toAlgHom := by
  obtain ⟨e, he, hef⟩ := f.exists_point (Q.baseMap.comp φ') r.toAlgHom fun a => by
    rw [r.map_algebraMap, hφ]
    rfl
  refine ⟨⟨e, fun {T} _ _ x g => ?_, he⟩, hef⟩
  refine LanglandsSpectral.algHom_ext_of_hom f (fun b => ?_) ?_
  · refine (congrArg (Q.isAlgebraCoaction.act x g) (he b)).trans ?_
    refine (Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver x g _).trans ?_
    refine Eq.trans ?_ (U₁.isAlgebraCoaction.act_algebraMap U₁.isTorsor.isInvariantOver _ _ b).symm
    exact (congrArg x (he b)).symm
  · rw [AlgHom.comp_assoc, hef, r.act_comp, U₀.isAlgebraCoaction.act_comp_of_isEquivariant
      U₁.isAlgebraCoaction f.isEquivariant, AlgHom.comp_assoc, hef]

end HopfAlgebra.AffineTorsor

namespace LanglandsStatement

open HopfAlgebra (HomFamily AffineTorsor)
open HopfAlgebra.AffineTorsor (HomOver)

variable {k H H' : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The map of torsors of a composite of a map of points and one of local systems, in both
orders. -/
theorem transportedMap_comm {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (m : A ⟶ A') {x y : ReductionPoint X} (f : x ⟶ y) :
    (transportedMap m (𝟙 y)).toAlgHom.comp (transportedMap (𝟙 A) f).toAlgHom =
      (transportedMap (𝟙 A') f).toAlgHom.comp (transportedMap m (𝟙 x)).toAlgHom := by
  let u : (A, x) ⟶ (A, y) := (𝟙 A, f)
  let u' : (A', x) ⟶ (A', y) := (𝟙 A', f)
  let v : (A, x) ⟶ (A', x) := (m, 𝟙 x)
  let v' : (A, y) ⟶ (A', y) := (m, 𝟙 y)
  have e : u ≫ v' = v ≫ u' := Prod.ext ((Category.id_comp m).trans (Category.comp_id m).symm)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
  have h := ((connectionTorsors k H X).map_comp u v').symm.trans
    ((congrArg (connectionTorsors k H X).map e).trans ((connectionTorsors k H X).map_comp v u'))
  exact congrArg (fun z : (connectionTorsors k H X).obj (A, x) ⟶
    (connectionTorsors k H X).obj (A', y) => z.map.toAlgHom) h

/-- **Restriction of a map along a family of homomorphisms to other parameters.** -/
theorem PushMap.exists_baseChange
    {E E' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {Q Q' : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k)))}
    {χ : HomFamily k H' H Q.toBunPoint.algebra} {g : E.toBunPoint.algebra ⟶ Q.toBunPoint.algebra}
    (r : PushMap E Q χ g) (m : E ⟶ E') (n : Q ⟶ Q')
    {g' : E'.toBunPoint.algebra ⟶ Q'.toBunPoint.algebra}
    (h : g ≫ n.toBunHom.map = m.toBunHom.map ≫ g') :
    ∃ r' : PushMap E' Q' (χ.restrict n.toBunHom.map.hom) g', ∀ x : ReductionPoint X,
      (r'.app x).toAlgHom.comp (transportedMap m (𝟙 x)).toAlgHom =
        (transportedMap n (𝟙 x)).toAlgHom.comp (r.app x).toAlgHom := by
  have key : ∀ x : ReductionPoint X, ∃ r' : HomOver ((χ.restrict n.toBunHom.map.hom).restrict
      Algebra.TensorProduct.includeLeft) (Algebra.TensorProduct.map g'.hom (AlgHom.id k x.1.obj))
      (pointRestriction E' x).torsor (pointRestriction Q' x).torsor,
      r'.toAlgHom.comp (transportedMap m (𝟙 x)).toAlgHom =
        (transportedMap n (𝟙 x)).toAlgHom.comp (r.app x).toAlgHom := fun x => by
    refine ((r.app x).homComp (transportedMap n (𝟙 x))
      (χ' := (χ.restrict n.toBunHom.map.hom).restrict Algebra.TensorProduct.includeLeft)
      (ψ' := Algebra.TensorProduct.map (g ≫ n.toBunHom.map).hom (AlgHom.id k x.1.obj))
      (fun {T} _ _ δ u => ?_) fun b => ?_).exists_extend (transportedMap m (𝟙 x)) fun b => ?_
    · exact congrArg (fun z : Q.toBunPoint.algebra →ₐ[k] T => χ.hom z u)
        (AlgHom.ext fun a => rfl)
    · exact DFunLike.congr_fun (Algebra.TensorProduct.ext'
        (g := Algebra.TensorProduct.map (g ≫ n.toBunHom.map).hom (AlgHom.id k x.1.obj))
        (h := (Algebra.TensorProduct.map n.toBunHom.map.hom (𝟙 x : x ⟶ x).1.hom.hom).comp
          (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))) fun _ _ => rfl) b
    · rw [h]
      exact DFunLike.congr_fun (Algebra.TensorProduct.ext'
        (g := Algebra.TensorProduct.map (m.toBunHom.map ≫ g').hom (AlgHom.id k x.1.obj))
        (h := (Algebra.TensorProduct.map g'.hom (AlgHom.id k x.1.obj)).comp
          (Algebra.TensorProduct.map m.toBunHom.map.hom (𝟙 x : x ⟶ x).1.hom.hom))
            fun _ _ => rfl) b
  choose r' hr' using key
  refine ⟨⟨r', fun {x y} f => ?_⟩, hr'⟩
  refine LanglandsSpectral.algHom_ext_of_hom (transportedMap m (𝟙 x)) (fun b => ?_)
    (AlgHom.ext fun a => ?_)
  · have e₁ := (transportedMap (𝟙 E') f).map_algebraMap b
    have e₂ := (r' x).map_algebraMap b
    refine (congrArg (r' y).toAlgHom e₁).trans (((r' y).map_algebraMap _).trans
      (Eq.trans (congrArg _ ?_) ((congrArg (transportedMap (𝟙 Q') f).toAlgHom e₂).trans
        ((transportedMap (𝟙 Q') f).map_algebraMap _)).symm))
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext'
      (g := (Algebra.TensorProduct.map g'.hom (AlgHom.id k y.1.obj)).comp
        (Algebra.TensorProduct.map (𝟙 E' : E' ⟶ E').toBunHom.map.hom f.1.hom.hom))
      (h := (Algebra.TensorProduct.map (𝟙 Q' : Q' ⟶ Q').toBunHom.map.hom f.1.hom.hom).comp
        (Algebra.TensorProduct.map g'.hom (AlgHom.id k x.1.obj))) fun _ _ => rfl) b
  · have e₁ := DFunLike.congr_fun (transportedMap_comm m f) a
    have e₂ := DFunLike.congr_fun (hr' y) ((transportedMap (𝟙 E) f).toAlgHom a)
    have e₃ := congrArg (transportedMap n (𝟙 y)).toAlgHom (DFunLike.congr_fun (r.natural f) a)
    have e₄ := DFunLike.congr_fun (transportedMap_comm n f) ((r.app x).toAlgHom a)
    have e₅ := congrArg (transportedMap (𝟙 Q') f).toAlgHom (DFunLike.congr_fun (hr' x) a)
    exact (congrArg (r' y).toAlgHom e₁.symm).trans (e₂.trans (e₃.trans (e₄.trans e₅.symm)))

end LanglandsStatement

end

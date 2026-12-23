import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Published2.Bruschlinsky
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.PathClass
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.Transvection

/-!
# Classes of loops in a surface

The proofs about the Birman–Craggs homomorphisms record a loop in a surface by its numbers of turns
under all maps of the surface to the circle. These numbers are the values of the image of the loop
under the Hurewicz map, and a map of the surface acts on them through the Bruschlinsky group.

## Main definitions

* `Published2.Links.BirmanCraggs.onClasses`: the values of a class of loops on the Bruschlinsky
  group.

## Main results

* `Published2.Links.BirmanCraggs.onClasses_pushClass`: the map of classes of loops is dual to the
  map of Bruschlinsky groups.
* `Published2.Links.BirmanCraggs.markedClass_apply`: the class of a based loop is its image under
  the Hurewicz map.
* `Published2.Links.BirmanCraggs.loopLattice_eq_closure`: these images generate the group of classes
  of the proofs.
-/

open Set Function Published2.Bruschlinsky StableMappingClass AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BirmanCraggs

variable {F : Type} [TopologicalSpace F]

/-- Homotopic maps to the circle turn equally often along a loop. -/
theorem winding_eq_of_homotopic {h k : C(F, AddCircle (1 : ℝ))} (hk : h.Homotopic k) {γ : ℝ → F}
    (hγ : IsLoop γ) : winding h γ = winding k γ := by
  obtain ⟨H⟩ := hk
  let Γ : ℝ → ℝ → unitInterval × F := fun s t => (projIcc 0 1 zero_le_one s, γ t)
  have hΓ : Continuous (uncurry Γ) :=
    (continuous_projIcc.comp continuous_fst).prodMk (hγ.continuous.comp continuous_snd)
  have e := winding_eq_of_homotopy hΓ (fun _ t => Prod.ext rfl (hγ.periodic t)) H.toContinuousMap
  have h0 : H.toContinuousMap ∘ Γ 0 = h ∘ γ := funext fun t => by simp [Γ]
  have h1 : H.toContinuousMap ∘ Γ 1 = k ∘ γ := funext fun t => by simp [Γ]
  rwa [winding, winding, h0, h1] at e

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The value of a class of loops on a map to the circle depends on its homotopy class alone. -/
theorem apply_eq_of_homotopic (x : loopLattice F) {h k : C(F, AddCircle (1 : ℝ))}
    (hk : h.Homotopic k) : x.1 h = x.1 k := by
  obtain ⟨_, n, rfl⟩ := x
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simpa using congrArg₂ (· + ·) hf hg
  | single γ m =>
    have : γ.toClass h = γ.toClass k := winding_eq_of_homotopic hk γ.isLoop
    simp [classSum, this]

/-- A map to the unit circle as a map to the circle of length one. -/
def angle : C(F, Circle) →* Multiplicative C(F, AddCircle (1 : ℝ)) where
  toFun u := Multiplicative.ofAdd
    (ContinuousMap.comp (AddCircle.homeomorphCircle one_ne_zero).symm u)
  map_one' := ContinuousMap.ext fun _ => (Homeomorph.symm_apply_eq _).2 <| by
    show 1 = AddCircle.homeomorphCircle one_ne_zero (0 : AddCircle (1 : ℝ))
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]
  map_mul' u v := ContinuousMap.ext fun x => (Homeomorph.symm_apply_eq _).2 <| by
    show u x * v x = AddCircle.homeomorphCircle one_ne_zero
      ((AddCircle.homeomorphCircle one_ne_zero).symm (u x) +
        (AddCircle.homeomorphCircle one_ne_zero).symm (v x) : AddCircle (1 : ℝ))
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
      ← AddCircle.homeomorphCircle_apply one_ne_zero,
      ← AddCircle.homeomorphCircle_apply one_ne_zero,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The values of a class of loops on the homotopy classes of maps to the circle. -/
def onClasses (x : loopLattice F) : BruschlinskyGroup F →+ ℤ :=
  MonoidHom.toAdditiveLeft ((homotopyCon F).lift (x.1.toMultiplicative.comp angle) fun _ _ h =>
    congrArg Multiplicative.ofAdd (apply_eq_of_homotopic x (.comp (.refl _) h)))

/-- The value on the homotopy class of a map is the value on the map. -/
theorem onClasses_homotopyClass (x : loopLattice F) (k : C(F, AddCircle (1 : ℝ))) :
    onClasses x (homotopyClass
      (ContinuousMap.comp (AddCircle.homeomorphCircle one_ne_zero) k)) = x.1 k :=
  congrArg x.1 (ContinuousMap.ext fun t => (Homeomorph.symm_apply_apply _ (k t)))

/-- A class of loops is determined by its values on homotopy classes of maps to the circle. -/
theorem onClasses_injective : Injective (onClasses (F := F)) := fun x y h =>
  Subtype.ext (AddMonoidHom.ext fun k => by
    rw [← onClasses_homotopyClass, h, onClasses_homotopyClass])

/-- **The map of classes of loops is dual to the map of Bruschlinsky groups.** A continuous map
carries classes of loops forward in such a way that the value on a map to the circle is the value
of the old class on the map composed with it. -/
theorem onClasses_pushClass [IsManifold (𝓡 2) ∞ F] (φ : C(F, F)) (x : loopLattice F) :
    onClasses (pushClass φ x) = (onClasses x).comp (pullback φ) := by
  ext u
  obtain ⟨u, rfl⟩ := (homotopyCon F).mk'_surjective u
  rfl

/-- **The class of a based loop in the surface is its image under the Hurewicz map**, for every map
`i` from a space `X` to the surface. Its value on a map `k` from the surface to the circle is the
number of the class in `H₁(S¹; ℤ) = ℤ` to which `k ∘ i` carries the image of the loop in
`H₁(X; ℤ)`. -/
theorem markedClass_apply [IsManifold (𝓡 2) ∞ F] {X : Type} [TopologicalSpace X] (i : C(X, F))
    (x₀ : X) (a : FundamentalGroup X x₀) (k : C(F, AddCircle (1 : ℝ))) :
    (markedClass i x₀ a).toAdd.1 k = UnitAddCircle.homologyOneEquiv
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (k.comp i))).hom (Published2.Homology.hurewiczMap x₀ a).toAdd) := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  set n : ℤ := (pathLatticeClass i γ).1 k with hn
  obtain ⟨θ, hθ, hl⟩ := Canon.exists_addCircle_lift
    ((k.comp i).continuous.comp γ.continuous_extend)
  have h1 : θ 1 = θ 0 + (n : ℤ) • (1 : ℝ) := by
    have := cast_pathLatticeClass i γ k
    rw [turnAlong, Canon.pathTurn_eq ((k.comp i).continuous.comp γ.continuous_extend)
      hθ.continuousOn fun t _ => hl t] at this
    rw [zsmul_one, hn, this]
    ring
  have h2 := (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 (γ.map (k.comp i).continuous)
    ⟨fun t => θ t, by fun_prop⟩ (fun t => (hl t).trans (by simp)) n).2 (by simpa using h1)
  refine Eq.symm ?_
  rw [Published2.Homology.toAdd_hurewiczMap, Hurewicz.loopClass_map]
  refine (Hurewicz.addCircleHomologyOneEquiv_loopClass _ 1 _ _).trans ?_
  exact (congrArg (fun m : Multiplicative ℤ => ((m.toAdd : ℤ) : ℤ)) h2).trans (Int.cast_id)

/-- **The classes of loops are those of the first homology.** The group of classes of the proofs is
generated by the images of based loops under the Hurewicz map, read as functions of the maps to the
circle. -/
theorem loopLattice_eq_closure [IsManifold (𝓡 2) ∞ F] :
    loopLattice F = AddSubgroup.closure {f | ∃ (x₀ : F) (a : FundamentalGroup F x₀),
      ∀ k, f k = UnitAddCircle.homologyOneEquiv
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom k)).hom (Published2.Homology.hurewiczMap x₀ a).toAdd)} := by
  apply le_antisymm
  · rintro _ ⟨n, rfl⟩
    induction n using Finsupp.induction_linear with
    | zero => exact map_zero (classSum (F := F)) ▸ zero_mem _
    | add f g hf hg => exact map_add (classSum (F := F)) f g ▸ add_mem hf hg
    | single γ m =>
      have h : classSum (Finsupp.single γ m) = m • γ.toClass := by simp [classSum]
      rw [h]
      let p : Path (γ.toFun 0) (γ.toFun 0) :=
        ⟨⟨fun t => γ.toFun t, γ.contMDiff.continuous.comp continuous_subtype_val⟩, rfl,
          by simpa using γ.periodic 0⟩
      have hp : pathLoop p = γ.toFun := funext fun t => by
        have h1 : p.extend (Int.fract t) = γ.toFun (Int.fract t) :=
          p.extend_apply ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        refine h1.trans ((congrArg γ.toFun ?_).trans (γ.periodic.sub_int_mul_eq ⌊t⌋))
        rw [mul_one, Int.self_sub_floor]
      refine zsmul_mem (AddSubgroup.subset_closure ?_) m
      refine ⟨γ.toFun 0, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), fun k => ?_⟩
      refine Eq.trans ?_ (markedClass_apply (ContinuousMap.id F) _ _ k)
      exact congrArg (winding k) hp.symm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro f ⟨x₀, a, hf⟩
    have h : f = (markedClass (ContinuousMap.id F) x₀ a).toAdd.1 := AddMonoidHom.ext fun k =>
      (hf k).trans (markedClass_apply (ContinuousMap.id F) x₀ a k).symm
    exact h ▸ (markedClass (ContinuousMap.id F) x₀ a).toAdd.2

end Published2.Links.BirmanCraggs

end

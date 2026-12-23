/-
Self-intersections modulo two after surgery on a circle in a closed four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodExchange
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.IntegralForm
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SphereClass
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TurnInvariance
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Connected
import Canon.Lemmas.Topology.DiscCone

/-!
# Self-intersections modulo two after surgery on a circle

Let no turn bound in a connected closed four-manifold, and let a second one arise from it by surgery
on a contractible circle.  A map back to the first manifold which is the identity off the circle, up
to homotopy, keeps the self-intersections modulo two of the classes off the new sphere.  It keeps
those of the other classes if and only if the circle tube is good.

## Main results

* `HandleCalculus.Gompf.hasOddSphere_iff_not_isGoodNull`: spheres of odd square after the surgery.
* `HandleCalculus.Gompf.closedForm_self_eq_iff`: self-intersections after the surgery.
* `HandleCalculus.Gompf.closedForm_self_eq_zero_iff`: those of classes in the kernel of a map.
-/

open Set Function Topology Metric Canon
open Canon.EdgeTwist
open HandleCalculus.Wall
open Manifold.CircleSurgery (circleVector retraction_coe)
open FurtherTheorems.StableTheory (AgreeOff)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A contractible circle bounds a disc. -/
theorem exists_disc_of_nullhomotopic {X : Type*} [TopologicalSpace X] {γ : C(Circle, X)}
    (h : γ.Nullhomotopic) : ∃ D : C(R2, X), ∀ θ, D (circleVector θ) = γ θ := by
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic h
  have hm : ∀ v : R2, Complex.orthonormalBasisOneI.repr.symm (foldDisc v) ∈ closedBall (0 : ℂ) 1 :=
    fun v => by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact norm_foldDisc_le v
  refine ⟨g.comp ⟨fun v => ⟨Complex.orthonormalBasisOneI.repr.symm (foldDisc v), hm v⟩,
    ((LinearIsometryEquiv.continuous _).comp foldDisc.continuous).subtype_mk _⟩, fun θ => ?_⟩
  rw [← hg]
  refine congrArg g (Subtype.ext ?_)
  show Complex.orthonormalBasisOneI.repr.symm (foldDisc (circleVector θ)) = θ
  rw [foldDisc_circleVector, LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [circleVector]

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier} {R : Type} [CommRing R]

/-- The boundary circles of the fibres of the new sphere tube bound discs off the new core if the
circle is contractible. -/
theorem exists_fibreDisc [ConnectedSpace Z.carrier] (e : IsExchange Z M T F h)
    (hn : e.circleTube.coreMap.Nullhomotopic) (s : S2) :
    ∃ D : C(R2, M.carrier), (∀ v, D v ∉ sphereCore F) ∧
      ∀ v, ‖v‖ = 1 → e.sphereTube.fibre s v = D v := by
  have hT := e.circleTube
  have hs := ne_zero_of_mem_unit_sphere s
  let γ : C(Circle, ↥(circleCore T)ᶜ) := ⟨fun θ => ⟨T ((s : EuclideanSpace ℝ (Fin 3)), θ),
    fun hc => hs (hT.mem_core_iff.1 hc)⟩,
    (hT.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hγ : γ.Nullhomotopic := by
    exact hT.nullhomotopic_off_core (hT.nullhomotopic_of_range hn
      ⟨fun θ => ⟨T ((s : EuclideanSpace ℝ (Fin 3)), θ), mem_range_self _⟩,
        (hT.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩)
  obtain ⟨D, hD⟩ := exists_disc_of_nullhomotopic hγ
  obtain ⟨ρ, hρ⟩ := e.exists_complementHomeomorph
  refine ⟨(inclOf (sphereCore F)ᶜ).comp ((ρ : C(_, _)).comp D), fun v => (ρ (D v)).2,
    fun v hv => ?_⟩
  obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
  show F (s, circleVector θ) = (ρ (D (circleVector θ)) : M.carrier)
  rw [hD, hρ]
  exact ((e.map_tube _ hs θ).trans (by simp [retraction_coe])).symm

/-- The exchange as a map of the complement of the circle. -/
def offCircle (e : IsExchange Z M T F h) : C(↥(circleCore T)ᶜ, M.carrier) :=
  ⟨fun z => h z, continuousOn_iff_continuous_domRestrict.1 fun z hz =>
    (e.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt⟩

/-- The classes off the new sphere are those off the circle. -/
theorem exists_pushHomology_offCircle (e : IsExchange Z M T F h)
    (u : (EdgeTwist.trivial ↥(sphereCore F)ᶜ R).Homology univ 2) :
    ∃ x : (EdgeTwist.trivial ↥(circleCore T)ᶜ R).Homology univ 2,
      pushHomology (EdgeTwist.trivial M.carrier R) (offCircle e) 2 x =
        pushHomology (EdgeTwist.trivial M.carrier R) (inclOf (sphereCore F)ᶜ) 2 u := by
  obtain ⟨ρ, hρ⟩ := e.exists_complementHomeomorph
  refine ⟨pushHomology (EdgeTwist.trivial _ R) (ρ.symm : C(_, _)) 2 u, ?_⟩
  have h1 : (offCircle e).comp (ρ.symm : C(↥(sphereCore F)ᶜ, ↥(circleCore T)ᶜ)) =
      inclOf (sphereCore F)ᶜ := ContinuousMap.ext fun y =>
    (hρ (ρ.symm y)).symm.trans (congrArg Subtype.val (ρ.apply_symm_apply y))
  rw [← h1]
  exact (pushHomology_comp (EdgeTwist.trivial M.carrier R) _ _ u).symm

/-- The surgery keeps the intersection numbers of the classes off the circle. -/
theorem closedForm_offCircle (e : IsExchange Z M T F h)
    (x y : (EdgeTwist.trivial ↥(circleCore T)ᶜ R).Homology univ 2) :
    closedForm M R (pushHomology (EdgeTwist.trivial M.carrier R) (offCircle e) 2 x)
        (pushHomology (EdgeTwist.trivial M.carrier R) (offCircle e) 2 y) =
      closedForm Z R (pushHomology (EdgeTwist.trivial Z.carrier R) (inclOf (circleCore T)ᶜ) 2 x)
        (pushHomology (EdgeTwist.trivial Z.carrier R) (inclOf (circleCore T)ᶜ) 2 y) := by
  have hU := e.circleTube.isClosed_core.isOpen_compl
  exact (closedForm_push hU (fun x y hxy => Subtype.ext (e.injOn x.2 y.2 hxy)) (fun _ => rfl)
    e.isLocalDiffeomorphAt e.preservesAt x y).trans
    (closedForm_push hU Subtype.val_injective (g := id) (fun _ => rfl)
      (fun u _ => (Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph u)
      (fun u _ => Z.orientation.preservesAt_id u) x y).symm

variable {κ : C(M.carrier, Z.carrier)}

/-- **Self-intersections off the new sphere** are those off the circle. -/
theorem closedForm_self_of_inclOf (e : IsExchange Z M T F h)
    (hκ : (κ.comp (offCircle e)).Homotopic (inclOf (circleCore T)ᶜ))
    (u : (EdgeTwist.trivial ↥(sphereCore F)ᶜ R).Homology univ 2) :
    closedForm M R (pushHomology (EdgeTwist.trivial M.carrier R) (inclOf (sphereCore F)ᶜ) 2 u)
        (pushHomology (EdgeTwist.trivial M.carrier R) (inclOf (sphereCore F)ᶜ) 2 u) =
      closedForm Z R (pushHomology (EdgeTwist.trivial Z.carrier R) κ 2
          (pushHomology (EdgeTwist.trivial M.carrier R) (inclOf (sphereCore F)ᶜ) 2 u))
        (pushHomology (EdgeTwist.trivial Z.carrier R) κ 2
          (pushHomology (EdgeTwist.trivial M.carrier R) (inclOf (sphereCore F)ᶜ) 2 u)) := by
  obtain ⟨x, hx⟩ := exists_pushHomology_offCircle e u
  rw [← hx, closedForm_offCircle]
  have h1 : pushHomology (EdgeTwist.trivial Z.carrier R) κ 2
      (pushHomology (EdgeTwist.trivial M.carrier R) (offCircle e) 2 x) =
        pushHomology (EdgeTwist.trivial Z.carrier R) (inclOf (circleCore T)ᶜ) 2 x :=
    (pushHomology_comp (EdgeTwist.trivial Z.carrier R) κ (offCircle e) x).symm.trans
      (pushHomology_trivial_congr hκ x)
  exact congrArg₂ (fun a b => closedForm Z R a b) h1.symm h1.symm

/-- The self-intersection modulo two of a class carried by a sphere. -/
theorem closedForm_sphere {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : Manifold.IsHomologyIntersectionForm M.orientation Q) (g : C(S2, M.carrier))
    (γ : (EdgeTwist.trivial S2 ℤ).Homology univ 2) :
    closedForm M (ZMod 2)
      (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
        (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ))
      (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
        (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ)) =
      (Q (push₂ g (trivialHomologyEquiv S2 ℤ 2 γ))
        (push₂ g (trivialHomologyEquiv S2 ℤ 2 γ)) : ZMod 2) := by
  rw [← mapTrivial_pushHomology, closedForm_mapTrivial, closedForm_int hQ,
    trivialHomologyEquiv_pushHomology]
  rfl

/-- It is zero if there are no spheres of odd square. -/
theorem closedForm_sphere_eq_zero (hM : ¬HasOddSphere M) (g : C(S2, M.carrier))
    (γ : (EdgeTwist.trivial S2 ℤ).Homology univ 2) :
    closedForm M (ZMod 2)
      (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
        (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ))
      (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
        (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ)) = 0 := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_form M.orientation
  rw [closedForm_sphere hQ, ZMod.intCast_eq_zero_iff_even, ← Int.not_odd_iff_even]
  exact fun h => hM ⟨Q, _, g, hQ, h⟩

/-- Self-intersections modulo two are additive. -/
theorem closedForm_add_self (x y : (EdgeTwist.trivial M.carrier (ZMod 2)).Homology univ 2) :
    closedForm M (ZMod 2) (x + y) (x + y) =
      closedForm M (ZMod 2) x x + closedForm M (ZMod 2) y y := by
  simp only [map_add, LinearMap.add_apply]
  rw [closedForm_symm y x]
  linear_combination CharTwo.add_self_eq_zero (closedForm M (ZMod 2) x y)

/-- A surgery on a circle keeps a four-manifold connected. -/
theorem connectedSpace_of_isExchange [ConnectedSpace Z.carrier] (e : IsExchange Z M T F h) :
    ConnectedSpace M.carrier := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  exact FurtherTheorems.StableTheory.connectedSpace_of_image
    e.circleTube.isPathConnected_compl_core.isConnected
    (fun x hx => (e.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt)
    (e.image_eq ▸ FurtherTheorems.StableTheory.dense_compl_image
      e.sphereTube.isLocalDiffeomorph.contMDiff.continuous e.sphereTube.injective)

/-- **Spheres of odd square** arise by the surgery if and only if the circle tube is not good. -/
theorem hasOddSphere_iff_not_isGoodNull [ConnectedSpace Z.carrier] (e : IsExchange Z M T F h)
    (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) (hn : e.circleTube.coreMap.Nullhomotopic) :
    HasOddSphere M ↔ ¬e.circleTube.IsGoodNull := by
  have := connectedSpace_of_isExchange e
  obtain ⟨z⟩ : Nonempty Z.carrier := inferInstance
  obtain ⟨m⟩ : Nonempty M.carrier := inferInstance
  refine ⟨fun hM hg => ?_, fun hg => by_contra fun hM => hg ?_⟩
  · obtain ⟨W, G, k, hW, eW⟩ := hg.exists_exchange hZ
    exact hZ z (turnBounds_of_hasOddSphere
      (hM.of_sphereProductSum (hW.of_equiv_right (eW.equiv_target e))) z)
  · exact e.isGoodNull (hZ z) (m := m) (fun hm => hM (hasOddSphere_of_turnBounds hm)) hn

/-- **Self-intersections after a surgery on a circle**, modulo two: they are the old ones, except
that for a tube which is not good those of the classes which meet the new sphere change. -/
theorem closedForm_self_eq_iff [ConnectedSpace Z.carrier] (e : IsExchange Z M T F h)
    (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) (hn : e.circleTube.coreMap.Nullhomotopic)
    (hκ : (κ.comp (offCircle e)).Homotopic (inclOf (circleCore T)ᶜ))
    (v : (EdgeTwist.trivial M.carrier (ZMod 2)).Homology univ 2) :
    closedForm M (ZMod 2) v v =
      closedForm Z (ZMod 2) (pushHomology (EdgeTwist.trivial Z.carrier (ZMod 2)) κ 2 v)
        (pushHomology (EdgeTwist.trivial Z.carrier (ZMod 2)) κ 2 v) ↔
      v ∈ LinearMap.range (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2))
        (inclOf (sphereCore F)ᶜ) 2) ∨ e.circleTube.IsGoodNull := by
  have hodd := hasOddSphere_iff_not_isGoodNull e hZ hn
  obtain ⟨z⟩ : Nonempty Z.carrier := inferInstance
  have hZo : ¬HasOddSphere Z := fun h => hZ z (turnBounds_of_hasOddSphere h z)
  let K := pushHomology (EdgeTwist.trivial Z.carrier (ZMod 2)) κ 2
  -- the change of the self-intersection
  let L := fun v : (EdgeTwist.trivial M.carrier (ZMod 2)).Homology univ 2 =>
    closedForm M (ZMod 2) v v - closedForm Z (ZMod 2) (K v) (K v)
  have hL : ∀ (g : C(S2, M.carrier)) (γ : (EdgeTwist.trivial S2 ℤ).Homology univ 2),
      closedForm Z (ZMod 2)
        (K (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
          (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ)))
        (K (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
          (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ))) = 0 := fun g γ => by
    have h := pushHomology_comp (EdgeTwist.trivial Z.carrier (ZMod 2)) κ g
      (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ)
    exact (congrArg₂ (fun a b => closedForm Z (ZMod 2) a b) h h).symm.trans
      (closedForm_sphere_eq_zero hZo (κ.comp g) γ)
  have s₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨D, hD, hDs⟩ := exists_fibreDisc e hn s₀
  obtain ⟨γ, hγ⟩ := exists_sphereClass e.sphereTube s₀ hD hDs
  have hs := hL (glueCaps _ D hDs) γ
  set s := pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) (glueCaps _ D hDs) 2
    (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ)
  have hu := fun u => sub_eq_zero.2 (closedForm_self_of_inclOf (R := ZMod 2) e hκ u)
  -- every class differs from a multiple of one sphere by one off the new sphere
  have key : ∀ v, v ∈ LinearMap.range (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2))
      (inclOf (sphereCore F)ᶜ) 2) ∨ L v = closedForm M (ZMod 2) s s := fun v => by
    obtain ⟨u, r, rfl⟩ := hγ v
    obtain rfl | rfl : r = 0 ∨ r = 1 := by
      revert r
      decide
    · rw [zero_smul, add_zero]
      exact .inl ⟨u, rfl⟩
    · rw [one_smul]
      refine .inr ((congrArg₂ (· - ·) (closedForm_add_self _ s) ((congrArg (fun a =>
        closedForm Z (ZMod 2) a a) (map_add K _ s)).trans (closedForm_add_self _ _))).trans ?_)
      linear_combination hu u - hs
  rw [← sub_eq_zero]
  change L v = 0 ↔ _
  by_cases hv : v ∈ LinearMap.range (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2))
      (inclOf (sphereCore F)ᶜ) 2)
  · refine iff_of_true ?_ (.inl hv)
    obtain ⟨u, rfl⟩ := hv
    exact hu u
  rw [(key v).resolve_left hv, or_iff_right hv]
  refine ⟨fun h0 => by_contra fun hg => ?_,
    fun hg => closedForm_sphere_eq_zero (fun h => hodd.1 h hg) _ _⟩
  obtain ⟨Q, γ', g, hQ, hg'⟩ := hodd.2 hg
  obtain ⟨γ', rfl⟩ := (trivialHomologyEquiv S2 ℤ 2).surjective γ'
  have h1 := (closedForm_sphere hQ g γ').trans (ZMod.intCast_eq_one_iff_odd.2 hg')
  have h2 : L (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) g 2
    (mapTrivial (Int.castRingHom (ZMod 2)) 2 γ')) = 0 :=
    (key _).elim (by rintro ⟨u, hu'⟩; exact hu' ▸ hu u) (·.trans h0)
  exact one_ne_zero (h1.symm.trans ((sub_eq_zero.1 h2).trans (hL g γ')))

/-- **Self-intersections in the kernel of a carried map.**  Let a map of the first manifold have a
left inverse up to homotopy, and let it agree with one of the surgered manifold off the circle.  In
the kernel of the latter the self-intersections are zero modulo two, except for those of the classes
which meet the new sphere if the tube is not good. -/
theorem closedForm_self_eq_zero_iff [ConnectedSpace Z.carrier] (e : IsExchange Z M T F h)
    (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) (hn : e.circleTube.coreMap.Nullhomotopic)
    {Y : Type} [TopologicalSpace Y] {f : C(Z.carrier, Y)} {g : C(M.carrier, Y)}
    (hg : AgreeOff ⟨Z, f⟩ ⟨M, g⟩ h (circleCore T)) {k : C(Y, Z.carrier)}
    (hk : (k.comp f).Homotopic (.id _))
    {v : (EdgeTwist.trivial M.carrier (ZMod 2)).Homology univ 2}
    (hv : pushHomology (EdgeTwist.trivial Y (ZMod 2)) g 2 v = 0) :
    closedForm M (ZMod 2) v v = 0 ↔
      v ∈ LinearMap.range (pushHomology (EdgeTwist.trivial M.carrier (ZMod 2))
        (inclOf (sphereCore F)ᶜ) 2) ∨ e.circleTube.IsGoodNull := by
  have hκ : ((k.comp g).comp (offCircle e)).Homotopic (inclOf (circleCore T)ᶜ) := by
    obtain ⟨H, hc, h0, h1⟩ := hg
    have h2 : (g.comp (offCircle e)).Homotopic (f.comp (inclOf (circleCore T)ᶜ)) :=
      ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => H (p.1, p.2), hc.comp_continuous (by fun_prop)
        fun p => p.2.2⟩, fun x => h0 x x.2, fun x => h1 x x.2⟩⟩
    exact ((ContinuousMap.Homotopic.refl k).comp h2).trans
      (hk.comp (ContinuousMap.Homotopic.refl (inclOf (circleCore T)ᶜ)))
  rw [← closedForm_self_eq_iff e hZ hn hκ]
  have h0 : pushHomology (EdgeTwist.trivial Z.carrier (ZMod 2)) (k.comp g) 2 v = 0 :=
    (pushHomology_comp (EdgeTwist.trivial Z.carrier (ZMod 2)) k g v).trans
      ((congrArg (pushHomology (EdgeTwist.trivial Z.carrier (ZMod 2)) k 2) hv).trans (map_zero _))
  rw [h0, map_zero]

end HandleCalculus.Gompf

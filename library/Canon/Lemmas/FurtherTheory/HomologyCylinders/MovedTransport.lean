/-
Path transports of the boundary which extend to a cobordism.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FurtherTheory.HomologyCylinders.Noncommuting

/-!
# Transports of the boundary that extend to a cobordism

A path transport of the model surface, a flat bundle over the boundary of a cobordism, extends to
the cobordism or not.  The transports of `F_g`, taken over to the boundary of the product, extend to
the product.  To the mapping cylinder of a homeomorphism they extend only if the homeomorphism
changes no loop at the rim for them.  In genus two and more the pushes of the rim conjugate the
values of a transport on these loops.

## Main results

* `FurtherTheory.HomologyCylinders.ExtendsTo`: the extension of a transport to a cobordism.
* `FurtherTheory.HomologyCylinders.exists_pushes_transport`,
  `FurtherTheory.HomologyCylinders.exists_push_transport`: the pushes and the transport.
* `FurtherTheory.HomologyCylinders.toFun_map_eq_of_extendsTo`: the condition on mapping cylinders.
* `FurtherTheory.HomologyCylinders.IsConjugation`: the cylinders that conjugate the values.
* `FurtherTheory.HomologyCylinders.exists_cylinder_commute_of_extendsTo`: the mapping cylinder of
  the push and its powers.
-/

open FiniteTypeFoundations Set unitInterval

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g f : ℕ} {G : Type*} [Group G]

/-- The path transport `θ` of the model surface **extends** to the cobordism `M`: it is the
restriction of a path transport of `M` to the boundary. -/
def ExtendsTo (θ : PathTransport (modelSurface g f) G) (M : Cobordism g f) : Prop :=
  ∃ τ : PathTransport M.carrier G, τ.comap M.param = θ

/-- Equivalent cobordisms have the same extendable transports. -/
theorem ExtendsTo.of_equivalent {θ : PathTransport (modelSurface g f) G} {M N : Cobordism g f}
    (hθ : ExtendsTo θ M) (h : M.Equivalent N) : ExtendsTo θ N := by
  obtain ⟨τ, rfl⟩ := hθ
  obtain ⟨F, hF, -⟩ := h
  refine ⟨τ.comap (F.symm : C(N.carrier, M.carrier)), ?_⟩
  refine PathTransport.ext' fun p => τ.toFun_congr _ _ fun t => ?_
  exact (congrArg F.symm (hF (p t)).symm).trans (F.symm_apply_apply _)

/-- The transport of the model surface given by a transport of `F_g` in every height. -/
def productTransport (τ : PathTransport (standardSurface g) G) :
    PathTransport (modelSurface g g) G :=
  τ.comap (ContinuousMap.fst.comp (productParam g))

/-- It extends to the product. -/
theorem extendsTo_identity (τ : PathTransport (standardSurface g) G) :
    ExtendsTo (productTransport τ) (Cobordism.identity g) :=
  ⟨τ.comap ContinuousMap.fst, rfl⟩

open Cobordism in
/-- **The condition on mapping cylinders**: if a transport extends like that of the product, the
homeomorphism does not change its values on the loops at the rim. -/
theorem toFun_map_eq_of_extendsTo {τ : PathTransport (standardSurface g) G}
    {φ : standardSurface g ≃ₜ standardSurface g} {hφ : FixesRim φ}
    (h : ExtendsTo (productTransport τ) (mappingCylinder φ hφ)) {p : standardSurface g}
    (hp : max |(p : Space) 0| |(p : Space) 1| = 1) (w : Path p p) :
    τ.toFun (w.map φ.continuous) = τ.toFun w := by
  obtain ⟨ρ, hρ⟩ := h
  have hval : ∀ {x y : modelSurface g g} (q : Path x y),
      ρ.toFun (q.map (mappingCylinder φ hφ).param.continuous) =
        τ.toFun (q.map (ContinuousMap.fst.comp (productParam g)).continuous) := fun q =>
    congrArg (fun θ : PathTransport (modelSurface g g) G => θ.toFun q) hρ
  let K : C(I × I, (mappingCylinder φ hφ).carrier) :=
    ⟨fun q => (φ (w q.1), ⟨2 * (q.2 : ℝ) - 1, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
      (φ.continuous.comp (w.continuous.comp continuous_fst)).prodMk (by fun_prop)⟩
  -- the vertical path over the point of the rim
  have hside : ∀ q : C(I, (mappingCylinder φ hφ).carrier),
      (∀ r : I, q r = (p, ⟨2 * (r : ℝ) - 1, by linarith [r.2.1], by linarith [r.2.2]⟩)) →
        ρ.along q = 1 := fun q hq => by
    have hz : (p : Space) 2 = 0 := apply_two_of_rim p.2 hp
    let v : I → sideFaces := fun r => ⟨(p : Space) + (2 * (r : ℝ) - 1) • vertical,
      by simpa [vertical] using hp,
      by simpa [vertical, hz] using abs_le.2 ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩
    have hv2 : ∀ r, ((v r : Space) 2) = 2 * (r : ℝ) - 1 := fun r => by simp [v, vertical, hz]
    have hv : ∀ r, (rimPoint (v r) : standardSurface g) = p := fun r => Subtype.ext (by
      show (v r : Space) - (v r : Space) 2 • vertical = p
      rw [hv2]; exact add_sub_cancel_right _ _)
    let V : Path (modelSide g g (v 0)) (modelSide g g (v 1)) :=
      ⟨⟨fun r => modelSide g g (v r), by fun_prop⟩, rfl, rfl⟩
    have h1 : ∀ r, q r = V.map (mappingCylinder φ hφ).param.continuous r := fun r => by
      refine (hq r).trans (Eq.trans ?_ (mappingCylinder_side hφ (v r)).symm)
      rw [hv]
      exact Prod.ext rfl (Subtype.ext (hv2 r).symm)
    have h2 : ∀ r, V.map (ContinuousMap.fst.comp (productParam g)).continuous r = p := fun r => by
      refine (Subtype.ext ?_ : _ = rimPoint (v r)).trans (hv r)
      show (v r : Space) - productHeight (v r) • vertical = _
      rw [productHeight_side (v r).2]
      rfl
    rw [ρ.along_eq q _ h1, hval, τ.toFun_congr _ (Path.refl p) h2, τ.map_refl]
  have hbot : ρ.along ⟨fun s => K (s, 0), by fun_prop⟩ = τ.toFun (w.map φ.continuous) := by
    rw [ρ.along_eq _ (((w.map φ.continuous).map (modelBottom g g).continuous).map
      (mappingCylinder φ hφ).param.continuous) fun s => ?_, hval]
    · exact τ.toFun_congr _ _ fun s => congrArg Prod.fst (productParam_bottom _)
    · refine Eq.trans ?_ (mappingCylinder_bottom hφ (φ (w s))).symm
      exact Prod.ext rfl (Subtype.ext (show 2 * ((0 : I) : ℝ) - 1 = -1 by simp))
  have htop : ρ.along ⟨fun s => K (s, 1), by fun_prop⟩ = τ.toFun w := by
    rw [ρ.along_eq _ ((w.map (modelTop g g).continuous).map
      (mappingCylinder φ hφ).param.continuous) fun s => ?_, hval]
    · exact τ.toFun_congr _ _ fun s => congrArg Prod.fst (productParam_top _)
    · refine Eq.trans ?_ (mappingCylinder_top hφ (w s)).symm
      exact Prod.ext rfl (Subtype.ext (show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num))
  have h0 : φ p = p := hφ p hp
  have key := ρ.along_square K
  rwa [hbot, htop, hside ⟨fun r => K (1, r), by fun_prop⟩ fun r =>
      Prod.ext ((congrArg φ w.target).trans h0) rfl,
    hside ⟨fun r => K (0, r), by fun_prop⟩ fun r => Prod.ext ((congrArg φ w.source).trans h0) rfl,
    mul_one, one_mul] at key

/-- **Pushes change transports.**  In genus two and more some transport has two given elements `x`
and `y` among its values on the loops at a point of the rim, and some homeomorphisms that fix the
rim and act trivially on the first homology conjugate these values by `x` and by `y`. -/
theorem exists_pushes_transport (hg : 2 ≤ g) (x y : G) :
    ∃ (p : standardSurface g) (τ : PathTransport (standardSurface g) G),
      max |(p : Space) 0| |(p : Space) 1| = 1 ∧ ∀ z, z = x ∨ z = y →
        (∃ w : Path p p, τ.toFun w = z) ∧ ∃ φ : standardSurface g ≃ₜ standardSurface g, FixesRim φ ∧
          firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id ∧
          ∀ w : Path p p, τ.toFun (w.map φ.continuous) = z * τ.toFun w * z⁻¹ := by
  obtain ⟨p, hp, μ, hpush⟩ := exists_push_standardSurface (g := g) (by omega)
  have := pathConnectedSpace_standardSurface g
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq p
    ((FreeGroup.lift (pairImages x y)).comp μ.toMonoidHom)
  have hval : ∀ w : Path p p, (τ.toFun w)⁻¹ = FreeGroup.lift (pairImages x y)
      (μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w))) := fun w =>
    DFunLike.congr_fun hτ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w))
  refine ⟨p, τ, hp, fun z hz => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, pairImages (g := g) x y s = z := hz.elim
    (fun h => ⟨.inl ⟨0, by omega⟩, by simp [pairImages, h]⟩)
    fun h => ⟨.inr ⟨0, by omega⟩, by simp [pairImages, h]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := Path.Homotopic.Quotient.mk_surjective
      (μ.symm (.of s)⁻¹ : FundamentalGroup (standardSurface g) p)
    refine ⟨w, ?_⟩
    have h2 : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)) = (.of s)⁻¹ :=
      (congrArg μ hw).trans (μ.apply_symm_apply _)
    rw [← inv_inj, hval, h2, map_inv, FreeGroup.lift_apply_of, hs]
  · obtain ⟨φ, hφ, h1, hα⟩ := hpush (μ.symm (.of s))
    refine ⟨φ, hφ, h1, fun w => ?_⟩
    have h2 := lift_pairImages_conj hg μ x y hα
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w))
    have h3 : FundamentalGroup.mapOfEq (φ : C(standardSurface g, standardSurface g)) (hφ p hp)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)) = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((w.map φ.continuous).cast (hφ p hp).symm (hφ p hp).symm)) := by
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
    rw [h3, ← hval, ← hval, μ.apply_symm_apply, FreeGroup.lift_apply_of, hs] at h2
    have h4 : τ.toFun (w.map φ.continuous) =
        τ.toFun ((w.map φ.continuous).cast (hφ p hp).symm (hφ p hp).symm) :=
      τ.toFun_congr _ _ fun _ => rfl
    rw [h4, ← inv_inj, h2]
    simp [mul_assoc]

/-- **A push changes transports.**  In genus two and more some homeomorphism that fixes the rim and
acts trivially on the first homology conjugates the values of some transport on the loops at a point
of the rim by a given element `x`, where a given element `y` is among these values. -/
theorem exists_push_transport (hg : 2 ≤ g) (x y : G) :
    ∃ (φ : standardSurface g ≃ₜ standardSurface g) (p : standardSurface g)
      (τ : PathTransport (standardSurface g) G), FixesRim φ ∧
        firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id ∧
        max |(p : Space) 0| |(p : Space) 1| = 1 ∧
        (∀ w : Path p p, τ.toFun (w.map φ.continuous) = x * τ.toFun w * x⁻¹) ∧
        ∃ w : Path p p, τ.toFun w = y := by
  obtain ⟨p, τ, hp, h⟩ := exists_pushes_transport hg x y
  obtain ⟨-, φ, hφ, h1, hx⟩ := h x (.inl rfl)
  exact ⟨φ, p, τ, hφ, h1, hp, hx, (h y (.inr rfl)).1⟩

open Cobordism CylinderLie

/-- The cylinder `c` is the mapping cylinder of a homeomorphism which conjugates the values of the
transport `τ` on the loops at `p` by `z`. -/
def IsConjugation (τ : PathTransport (standardSurface g) G) (p : standardSurface g) (z : G)
    (c : Cylinder g) : Prop :=
  ∃ (ψ : standardSurface g ≃ₜ standardSurface g) (hψ : FixesRim ψ),
    c.1 = CobordismClass.mk (mappingCylinder ψ hψ) ∧
      ∀ w : Path p p, τ.toFun (w.map ψ.continuous) = z * τ.toFun w * z⁻¹

variable {τ : PathTransport (standardSurface g) G} {p : standardSurface g} {x y : G}
  {c d : Cylinder g}

/-- The product conjugates by `1`. -/
theorem IsConjugation.one : IsConjugation τ p 1 1 :=
  ⟨Homeomorph.refl _, FixesRim.refl, (Quot.sound equivalent_mappingCylinder_refl).symm, fun w => by
    rw [one_mul, inv_one, mul_one]
    exact τ.toFun_congr _ _ fun _ => rfl⟩

/-- A composite conjugates by the product of the elements. -/
theorem IsConjugation.mul (hp : max |(p : Space) 0| |(p : Space) 1| = 1)
    (hc : IsConjugation τ p x c) (hd : IsConjugation τ p y d) :
    IsConjugation τ p (x * y) (c * d) := by
  obtain ⟨φ, hφ, hcφ, hx⟩ := hc
  obtain ⟨ψ, hψ, hdψ, hy⟩ := hd
  refine ⟨ψ.trans φ, hψ.trans hφ, ?_, fun w => ?_⟩
  · exact (congrArg₂ CobordismClass.comp hdψ hcφ).trans
      (CobordismClass.comp_mk (isComposite_mappingCylinder hψ hφ))
  · have h2 := hx ((w.map ψ.continuous).cast (hψ p hp).symm (hψ p hp).symm)
    have h3 : τ.toFun ((w.map ψ.continuous).cast (hψ p hp).symm (hψ p hp).symm) =
        τ.toFun (w.map ψ.continuous) := τ.toFun_congr _ _ fun _ => rfl
    have h4 : τ.toFun (w.map (ψ.trans φ).continuous) = τ.toFun
        (((w.map ψ.continuous).cast (hψ p hp).symm (hψ p hp).symm).map φ.continuous) :=
      τ.toFun_congr _ _ fun _ => rfl
    rw [h4, h2, h3, hy]
    group

/-- A power conjugates by the power of the element. -/
theorem IsConjugation.pow (hp : max |(p : Space) 0| |(p : Space) 1| = 1)
    (hc : IsConjugation τ p x c) (n : ℕ) : IsConjugation τ p (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using IsConjugation.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp hc

/-- If the transport extends to the cylinder like to the product, the element commutes with all its
values. -/
theorem IsConjugation.commute (hp : max |(p : Space) 0| |(p : Space) 1| = 1)
    (hc : IsConjugation τ p x c) {M : Cobordism g g} (hM : Quot.mk _ M = c.1)
    (h : ExtendsTo (productTransport τ) M) (w : Path p p) : Commute x (τ.toFun w) := by
  obtain ⟨ψ, hψ, hcψ, hx⟩ := hc
  have h2 := toFun_map_eq_of_extendsTo (h.of_equivalent (equivalent_of_mk_eq (hM.trans hcψ))) hp w
  rw [hx] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

/-- **A homology cylinder that representations tell from the product**, with all its powers: some
transport extends to the product, and to the power `n` only if `x ^ n` commutes with `y`. -/
theorem exists_cylinder_commute_of_extendsTo (hg : 2 ≤ g) (x y : G) :
    ∃ (c : Cylinder g) (θ : PathTransport (modelSurface g g) G),
      ExtendsTo θ (Cobordism.identity g) ∧
        ∀ (n : ℕ) (M : Cobordism g g), Quot.mk _ M = (c ^ n).1 → ExtendsTo θ M →
          Commute (x ^ n) y := by
  obtain ⟨φ, p, τ, hφ, h1, hp, hx, w, rfl⟩ := exists_push_transport hg x y
  have hc : IsConjugation τ p x (.mk (mappingCylinder φ hφ)
    (isHomologyCylinder_mappingCylinder hφ h1)) := ⟨φ, hφ, rfl, hx⟩
  exact ⟨_, productTransport τ, extendsTo_identity τ, fun n _ hM h =>
    (hc.pow hp n).commute hp hM h w⟩

end FurtherTheory.HomologyCylinders

end

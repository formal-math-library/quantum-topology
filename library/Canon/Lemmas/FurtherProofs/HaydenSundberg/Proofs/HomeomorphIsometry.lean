/-
Homeomorphisms of hyperbolic manifolds of finite volume act on the group as isometries.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.MapHomomorphism
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity

/-!
# The isometry of a homeomorphism

A homeomorphism of a space with a complete hyperbolic structure lifts to hyperbolic space, and the
lift moves the group of the structure by an automorphism.  When the volume is finite this is the
conjugation by an isometry.  If the isometry lies in the group, the homeomorphism induces the
identity of the fundamental group after a change of base point.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isometry_of_homeomorph`: the lift and the isometry.
* `FurtherProofs.HaydenSundberg.isRealizedBy_id_of_mem`: an isometry in the group.
-/

noncomputable section

open Hyperbolic Function

namespace FurtherProofs.HaydenSundberg

variable {X : Type*} [TopologicalSpace X]

/-- **A homeomorphism acts on the group as an isometry.**  A homeomorphism `f` of a space with a
complete hyperbolic structure of finite volume has a lift `F` to hyperbolic space, and there is an
isometry `h` that normalises the group and by which `F` moves its elements. -/
theorem exists_isometry_of_homeomorph (S : CompleteStructure X) (hS : S.volume ≠ ⊤) (f : X ≃ₜ X) :
    ∃ (F : C(UpperHalfSpace, UpperHalfSpace)) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ z, S.proj (F z) = f (S.proj z)) ∧ S.Γ.map (MulAut.conj h).toMonoidHom = S.Γ ∧
      ∀ g ∈ S.Γ, ∀ z, F (g z) = (h * g * h⁻¹) (F z) := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨w, hw⟩ := S.proj_surj (f (S.proj o))
  obtain ⟨F, hFo, hF⟩ := VolumeConjecture.Expansion.exists_lift
    ⟨f, f.continuous⟩ hw
  obtain ⟨G, hGw, hG⟩ := VolumeConjecture.Expansion.exists_lift
    ⟨f.symm, f.symm.continuous⟩ (p₀ := w) (q₀ := o) (by rw [hw]; exact (f.symm_apply_apply _).symm)
  replace hF : ∀ z, S.proj (F z) = f (S.proj z) := hF
  replace hG : ∀ z, S.proj (G z) = f.symm (S.proj z) := hG
  have key : ∀ (A B : C(UpperHalfSpace, UpperHalfSpace)) (z₀ : UpperHalfSpace), A z₀ = B z₀ →
      (∀ z, S.proj (A z) = S.proj (B z)) → ∀ z, A z = B z := fun A B z₀ h0 h z => by
    obtain ⟨g, hg, hgz⟩ := exists_mem_eq_of_proj_eq S A B h
    have : g = 1 := S.free g hg (B z₀) (by rw [← hgz, h0])
    rw [hgz, this]
    rfl
  have hGF : ∀ z, G (F z) = z := key (G.comp F) (.id _) o (by simp [hFo, hGw]) fun z => by
    simp [hF, hG]
  have hFG : ∀ z, F (G z) = z := key (F.comp G) (.id _) w (by simp [hFo, hGw]) fun z => by
    simp [hF, hG]
  have hθ : ∀ g : S.Γ, ∃ δ : S.Γ, ∀ z, F (g.1 z) = δ.1 (F z) := fun g => by
    obtain ⟨δ, hδ, h⟩ := exists_mem_eq_of_proj_eq S (F.comp ⟨g.1, g.1.continuous⟩) F fun z => by
      simp [hF, S.proj_apply_of_mem g.2]
    exact ⟨⟨δ, hδ⟩, h⟩
  have hθ' : ∀ g : S.Γ, ∃ δ : S.Γ, ∀ z, G (g.1 z) = δ.1 (G z) := fun g => by
    obtain ⟨δ, hδ, h⟩ := exists_mem_eq_of_proj_eq S (G.comp ⟨g.1, g.1.continuous⟩) G fun z => by
      simp [hG, S.proj_apply_of_mem g.2]
    exact ⟨⟨δ, hδ⟩, h⟩
  choose θ hθ using hθ
  choose θ' hθ' using hθ'
  let Θ : S.Γ ≃* S.Γ :=
    { toFun := θ
      invFun := θ'
      left_inv := fun g => Subtype.ext <| IsometryEquiv.ext fun z => by
        rw [← hGF z, ← hθ', ← hθ, hGF, hGF]
      right_inv := fun g => Subtype.ext <| IsometryEquiv.ext fun z => by
        rw [← hFG z, ← hθ, ← hθ', hFG, hFG]
      map_mul' := fun a b => Subtype.ext <| IsometryEquiv.ext fun z => by
        rw [← hFG z, ← hθ]
        show F (a.1 (b.1 (G z))) = (θ a).1 ((θ b).1 (F (G z)))
        rw [hθ, hθ] }
  obtain ⟨h, hh⟩ := VolumeConjecture.Expansion.SmallKnots.exists_conj_of_mulEquiv S S hS hS Θ
  refine ⟨F, h, hF, Subgroup.ext fun g => ⟨?_, fun hg => ?_⟩, fun g hg z => ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact (congrArg (· ∈ S.Γ) (hh ⟨g, hg⟩)).mp (Θ ⟨g, hg⟩).2
  · obtain ⟨γ, hγ⟩ := Θ.surjective ⟨g, hg⟩
    exact ⟨γ, γ.2, (hh γ).symm.trans (congrArg Subtype.val hγ)⟩
  · rw [← hh ⟨g, hg⟩]
    exact hθ ⟨g, hg⟩ z

/-- **An isometry in the group.**  If the isometry by which the lift of `f` moves the group lies in
the group, then `f` induces the identity of the fundamental group after a change of base point. -/
theorem isRealizedBy_id_of_mem (S : CompleteStructure X) {f : X ≃ₜ X}
    {F : C(UpperHalfSpace, UpperHalfSpace)} {h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hF : ∀ z, S.proj (F z) = f (S.proj z))
    (hFh : ∀ g ∈ S.Γ, ∀ z, F (g z) = (h * g * h⁻¹) (F z)) (hh : h ∈ S.Γ) (x : X) :
    FundamentalGroup.IsRealizedBy (MonoidHom.id (FundamentalGroup X x)) ⟨f, f.continuous⟩ := by
  have hc := S.proj_isQuotientCoveringMap.isCoveringMap
  -- the lift that commutes with the group
  set E : C(UpperHalfSpace, UpperHalfSpace) :=
    ⟨fun z => h⁻¹ (F z), (h⁻¹).continuous.comp F.continuous⟩ with hE
  have hEp : ∀ z, S.proj (E z) = f (S.proj z) := fun z =>
    (S.proj_apply_of_mem (S.Γ.inv_mem hh) (F z)).trans (hF z)
  have hEg : ∀ g ∈ S.Γ, ∀ z, E (g z) = g (E z) := fun g hg z => by
    show h⁻¹ (F (g z)) = g (h⁻¹ (F z))
    rw [hFh g hg]
    exact IsometryEquiv.inv_apply_self h _
  obtain ⟨z, rfl⟩ := S.proj_surj x
  obtain ⟨γ⟩ : Nonempty (Path (E z) z) := ⟨PathConnectedSpace.somePath _ _⟩
  refine ⟨(γ.map hc.continuous).cast (hEp z).symm rfl, fun α => ?_⟩
  -- the lift of the loop
  set A := hc.liftPath α.toContinuousMap z α.source
  have hA0 : A 0 = z := hc.liftPath_zero _ _ _
  have hAp : ∀ t, S.proj (A t) = α t := fun t => congrFun (hc.liftPath_lifts _ _ _) t
  obtain ⟨g, hg, hgz⟩ : ∃ g ∈ S.Γ, g z = A 1 := S.proj_eq_iff_exists_mem.1
    ((hAp 1).trans α.target).symm
  let a : Path z (g z) := ⟨A, hA0, hgz.symm⟩
  let b : Path (E z) (g (E z)) := (a.map E.continuous).cast rfl (hEg g hg z).symm
  let c : Path z (g z) := (γ.symm.trans b).trans (γ.map g.continuous)
  have hac : (a.map hc.continuous).Homotopic (c.map hc.continuous) :=
    (SimplyConnectedSpace.paths_homotopic a c).map ⟨S.proj, hc.continuous⟩
  have hgz' : S.proj (g z) = S.proj z := S.proj_apply_of_mem hg z
  have h1 : α = (a.map hc.continuous).cast rfl hgz'.symm := by
    ext t
    exact (hAp t).symm
  have h2 : (((γ.map hc.continuous).cast (hEp z).symm rfl).symm.trans (α.map f.continuous)).trans
      ((γ.map hc.continuous).cast (hEp z).symm rfl) =
        (c.map hc.continuous).cast rfl hgz'.symm := by
    ext t
    have hb : ∀ u, S.proj (E (A u)) = f (α u) := fun u => (hEp _).trans (congrArg f (hAp u))
    have hg' : ∀ u, S.proj (g (γ u)) = S.proj (γ u) := fun u => S.proj_apply_of_mem hg _
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply, c, b, a]
    split_ifs
    · rfl
    · exact (hb _).symm
    · exact (hg' _).symm
  have h3 : α.Homotopic
      ((((γ.map hc.continuous).cast (hEp z).symm rfl).symm.trans (α.map f.continuous)).trans
        ((γ.map hc.continuous).cast (hEp z).symm rfl)) := by
    rw [h2]
    conv_lhs => rw [h1]
    exact hac
  exact congrArg FundamentalGroup.fromPath (Quotient.sound h3)

end FurtherProofs.HaydenSundberg

end

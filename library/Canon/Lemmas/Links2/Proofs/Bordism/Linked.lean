import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.BHMV.LinkedReversal
import Canon.Bridge.Proofs.BHMV.LinkedSum
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Lemmas.Links2.FramedLink.Isotopy
import Canon.Lemmas.Links2.Proofs.Skein.LinkClass
import Canon.Published2.LinkedBordism

/-!
# Linked bordisms

`Canon.LinkedBordism` and the official `Published2.LinkedBordism` are both an oriented bordism of
two surfaces with Lagrangian subspaces, with an integer weight and a framed link in its interior.
In the proofs the link consists of closed curves with a vector field along them, officially it is a
union of annuli; the links correspond up to isotopy, and isotopic links give equivalent linked
bordisms. So the equivalence classes of the two notions are in bijection, and the bijection respects
gluings, disjoint unions, cylinders and reversals. Every surface with a Lagrangian subspace of the
proofs is `M.toOther` for one official extended surface `M`.

## Main definitions and results

* `Published2.Links.LinkedBordism.toProofs`: an official linked bordism as one of the proofs.
* `Published2.Links.LinkedBordism.isEquivalent_toProofs_iff`: the two notions of equivalence.
* `Published2.Links.LinkedBordism.classEquiv`: the equivalence classes of linked bordisms.
* `Published2.Links.LinkedBordism.toProofs_comp`, `toProofs_sum`, `toProofs_mappingCylinder`,
  `toProofs_reverse`: the operations.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace Published2.Links.LinkedBordism

section Orientation

variable {A B C D : ClosedOrientedManifold 2} {W : BordismB A B} {Z : BordismB C D}

/-- A map of 3-manifolds preserves orientations exactly where it does so over `ℝ² × [0, ∞)`. -/
theorem preservesAt_toOtherPoint_iff {f : W.carrier → Z.carrier} {w : W.carrier}
    (hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f w) :
    Canon.PreservesOrientationAt W.toOther.orientation Z.toOther.orientation
        (Z.toOtherPoint ∘ f ∘ W.toOtherPoint.symm) (W.toOtherPoint w) ↔
      W.orientation.PreservesAt Z.orientation f w :=
  (Manifold.Orientation.preservesAt_iff_other
    (OverCollarModel.orientation W.carrier W.orientation)
    (OverCollarModel.orientation Z.carrier Z.orientation) _ _).symm.trans
    ((Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
      (((OverCollarModel.diffeomorph Z.carrier).mdifferentiable (by simp) _).comp w hd)).trans
      (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd))

/-- Framed links in a bordism are isotopic if their cores and widths are. -/
theorem isotopicB_of_isIsotopic_toOtherLink {K K' : FramedLink (𝓡∂ (2 + 1)) W.carrier}
    (h : (W.toOtherLink K).IsIsotopic (W.toOtherLink K')) : K.IsotopicB K' := by
  let e := W.toOtherDiffeomorph
  let o := OverCollarModel.orientation W.carrier W.orientation
  have ho : o.Preserves W.orientation e.symm :=
    Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation
  have key (L : FramedLink (𝓡∂ (2 + 1)) W.carrier) :
      ∃ L₀ : FramedLink (Canon.collarModel 2) W.toOther.carrier,
        linkClass (W.toOtherLink L) = Quotient.mk (FramedLink.isotopySetoid _ _) L₀ ∧
          (L₀.map e.symm : FramedLink (𝓡∂ (2 + 1)) W.carrier) = L := by
    obtain ⟨n, b, hb, hL⟩ := exists_bands_image L e.injective fun x _ => e.isLocalDiffeomorph x
    refine ⟨⟨_, n, b, hb, hL⟩, W.linkClass_toOtherLink L _ rfl, SetLike.coe_injective ?_⟩
    rw [FramedLink.coe_map e.symm.contMDiff e.symm.injective ho]
    exact e.toEquiv.symm_image_image L
  obtain ⟨K₀, hK₀, hK⟩ := key K
  obtain ⟨K₀', hK₀', hK'⟩ := key K'
  have h1 : linkClass (W.toOtherLink K) = linkClass (W.toOtherLink K') := by
    rw [← LinkClass.linkClassEquiv_mk o (by simp) (W.isInterior_toOtherLink K),
      ← LinkClass.linkClassEquiv_mk o (by simp) (W.isInterior_toOtherLink K')]
    exact congrArg _ (Quotient.sound h)
  rw [hK₀, hK₀'] at h1
  rw [← hK, ← hK']
  exact FramedLink.IsotopicB.map e.symm.contMDiff e.symm.injective ho (Quotient.exact h1)

end Orientation

variable {M N : BordismB.ExtendedSurface}

/-- An official linked bordism as one of the proofs, with the cores of the annuli of the link and
the vectors across them. -/
def toProofs (W : Published2.LinkedBordism M N) : Canon.LinkedBordism M.toOther N.toOther :=
  W.toExtendedBordismB.toLinked W.link

/-- **The two notions of equivalent linked bordisms agree.** -/
theorem isEquivalent_toProofs_iff {W W' : Published2.LinkedBordism M N} :
    (toProofs W).IsEquivalent (toProofs W') ↔ W.IsEquivalent W' := by
  refine ⟨?_, fun ⟨hw, ψ, hψ, hin, hout, hL⟩ =>
    ExtendedBordismB.toLinked_isEquivalent ψ hψ hin hout hw hL.symm⟩
  rintro ⟨hw, φ, hφ, hin, hout, hL⟩
  let e := W.toBordismB.toOtherDiffeomorph
  let e' := W'.toBordismB.toOtherDiffeomorph
  let ψ := (e.trans φ).trans e'.symm
  have hψ : CGP.IsBordismEquiv W.toBordismB W'.toBordismB ψ := by
    refine ⟨fun w => (preservesAt_toOtherPoint_iff (ψ.mdifferentiable (by simp) w)).1
      (hφ (W.toBordismB.toOtherPoint w)), ?_, ?_⟩
    · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := 2) hin
      exact ⟨ε, hε, fun p hp => W'.toBordismB.toOtherPoint.injective (he p hp)⟩
    · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := 2) hout
      exact ⟨ε, hε, fun p hp => W'.toBordismB.toOtherPoint.injective (he p hp)⟩
  obtain ⟨n, b, hb, hbL⟩ : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → W.toBordismB.carrier)
      (hb : IsBandFamily (𝓡∂ (2 + 1)) b), (W.link : Set W.toBordismB.carrier) = bandSet b ∧
        (W.toBordismB.toOtherLink W.link).support =
          tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) e '' (bandLink hb.isBandGerm).support :=
    ⟨_, _, W.link.exists_bands.choose_spec.choose_spec.1,
      W.link.exists_bands.choose_spec.choose_spec.2,
      support_bandLink_comp _ _ fun _ _ => e.mdifferentiable (by simp) _⟩
  have hψb : IsBandFamily (𝓡∂ (2 + 1)) fun i p => ψ (b i p) :=
    hb.comp_of_injOn ψ.contMDiff ψ.injective.injOn
      (fun x _ => ((ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective)
      fun _ ⟨i, s, t, ht, hx⟩ => by
        rw [← hx]
        exact ((ψ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hb.2.2.2.2 i s t ht)
  let K : FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier := ⟨_, n, _, hψb, rfl⟩
  have hK : ψ '' (W.link : Set W.toBordismB.carrier) = K := by
    rw [hbL.1, ← bandSet_comp]
    rfl
  have h1 : (W'.toBordismB.toOtherLink K).IsIsotopic (W'.toBordismB.toOtherLink W'.link) := by
    refine .trans _ _ _ (.symm _ _ (W'.toBordismB.isIsotopic_toOtherLink_of_support hψb rfl ?_)) hL
    refine (Canon.FramedLink.support_mapAt _ _ _).trans ?_
    refine (congrArg (tangentMap _ _ φ '' ·) hbL.2).trans ?_
    rw [support_bandLink_comp hb.isBandGerm hψb.isBandGerm
      fun _ _ => ψ.mdifferentiable (by simp) _]
    refine (Canon.image_image_tangentMap (fun _ _ => e.mdifferentiable (by simp) _)
      fun _ _ => φ.mdifferentiable (by simp) _).trans ((Canon.image_image_tangentMap
        (fun _ _ => ψ.mdifferentiable (by simp) _)
          fun _ _ => e'.mdifferentiable (by simp) _).trans ?_).symm
    exact congrArg (tangentMap _ _ · '' _) (funext fun w => e'.apply_symm_apply _)
  obtain ⟨χ, hχ, hχK⟩ := exists_isBordismEquiv_of_isotopicB (isotopicB_of_isIsotopic_toOtherLink h1)
  obtain ⟨ho, hin', hout'⟩ := hψ.trans hχ
  refine ⟨hw, ψ.trans χ, ho, hin', hout', ?_⟩
  rw [← hχK, ← hK, image_image]
  rfl

/-- Every linked bordism of the proofs is equivalent to an official one. -/
theorem exists_isEquivalent_toProofs (X : Canon.LinkedBordism M.toOther N.toOther) :
    ∃ W : Published2.LinkedBordism M N, X.IsEquivalent (toProofs W) := by
  obtain ⟨W, K, h⟩ := ExtendedBordismB.exists_toLinked_isEquivalent X
  exact ⟨⟨W, K⟩, h⟩

variable (M N) in
/-- **Linked bordisms** of the proofs are the official ones, up to equivalence. -/
def classEquiv :
    Quot (Published2.LinkedBordism.IsEquivalent (M := M) (N := N)) ≃
      Quot (Canon.LinkedBordism.IsEquivalent (S := M.toOther) (T := N.toOther)) :=
  Equiv.ofBijective (Quot.map toProofs fun _ _ => isEquivalent_toProofs_iff.2) <| by
    have h : Equivalence (Canon.LinkedBordism.IsEquivalent (S := M.toOther) (T := N.toOther)) :=
      ⟨.refl, .symm, .trans⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨W⟩ ⟨W'⟩ hW
      exact Quot.sound (isEquivalent_toProofs_iff.1 ((h.quot_mk_eq_iff _ _).1 hW))
    · rintro ⟨X⟩
      obtain ⟨W, hW⟩ := exists_isEquivalent_toProofs X
      exact ⟨Quot.mk _ W, (Quot.sound hW).symm⟩

variable {P M' N' : BordismB.ExtendedSurface}

/-- **Composition.** The composite of two linked bordisms of the proofs is the official one. -/
theorem toProofs_comp (W₁ : Published2.LinkedBordism M N) (W₂ : Published2.LinkedBordism N P) :
    ((toProofs W₁).comp (toProofs W₂)).IsEquivalent (toProofs (W₁.comp W₂)) :=
  ExtendedBordismB.IsGluing.toLinked_comp_isEquivalent (X := (W₁.comp W₂).toExtendedBordismB)
    ⟨isGluing_glue _ _, _, N.isIntersectionForm_intersectionForm, rfl⟩ rfl

/-- **Disjoint union.** The disjoint union of two linked bordisms of the proofs is the official
one. -/
theorem toProofs_sum (W : Published2.LinkedBordism M N) (W' : Published2.LinkedBordism M' N') :
    (cast (congrArg₂ Canon.LinkedBordism (ExtendedSurface.toOther_sum M M')
        (ExtendedSurface.toOther_sum N N')) (toProofs (W.sum W'))).IsEquivalent
      ((toProofs W).sum (toProofs W')) :=
  ExtendedBordismB.toLinked_sum_isEquivalent _ _ rfl

/-- **Cylinders.** The cylinder of a diffeomorphism in the proofs is its official mapping
cylinder. -/
theorem toProofs_mappingCylinder (f : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hf : M.surface.orientation.Preserves N.surface.orientation f) :
    (Canon.LinkedBordism.cylinder (S := M.toOther) (T := N.toOther) f
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hf)).IsEquivalent
      (toProofs (Published2.LinkedBordism.mappingCylinder f hf)) :=
  ExtendedBordismB.cylinder_isEquivalent_toLinked_mappingCylinder f hf

/-- **Reversal.** The reversed linked bordism of the proofs is the official one. -/
theorem toProofs_reverse (W : Published2.LinkedBordism M N) :
    (toProofs W.reverse).IsEquivalent (toProofs W).reverse :=
  W.toExtendedBordismB.toLinked_reverse_isEquivalent W.link

end Published2.Links.LinkedBordism

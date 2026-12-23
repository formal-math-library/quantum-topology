import Canon.Lemmas.Links2.Proofs.Seifert.Matrix
import Canon.Lemmas.Links2.Proofs.Seifert.PushOff
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass
import Canon.StandardForms.Blanchfield.SeifertMatrix

/-!
# Linking matrices of curves on a Seifert surface

`Canon.SeifertSurface.HasLinkingMatrix` reads a matrix off curves of a Seifert surface of `ℝ³`, as
the linking numbers of the curves with their push-offs along the normal.  The official matrices
`StandardForms.Blanchfield.IsSeifertMatrixInBasis` belong to a basis of the first homology of a
Seifert surface of the 3-sphere and to a positive push-off.  They are the same numbers.
-/

open Set Filter Topology Metric Knot StandardForms.Blanchfield FundamentalGroup Canon.GaussIntegral
open CategoryTheory AlgebraicTopology
open Canon (AreDisjointLoops linkingNumber)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Seifert

/-- The linking number of a closed curve of a Seifert surface with the push-off of another one does
not change if the curves are replaced by freely homotopic ones. -/
theorem linkingNumber_pushOff_eq_of_representsLoop {L : Canon.Link} (S : Canon.SeifertSurface L)
    {x : S.carrier} {g g' : FundamentalGroup S.carrier x} {a a' b b' : C(Circle, S.carrier)}
    (ha : RepresentsLoop g a) (ha' : RepresentsLoop g a') (hb : RepresentsLoop g' b)
    (hb' : RepresentsLoop g' b') {ε : ℝ} (hε : ∀ p ∈ S.carrier, S.pushOff ε p ∉ S.carrier)
    (h : AreDisjointLoops (fun t => (a (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => S.pushOff ε (b (Circle.exp (2 * Real.pi * t))))
    (h' : AreDisjointLoops (fun t => (a' (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => S.pushOff ε (b' (Circle.exp (2 * Real.pi * t)))) :
    linkingNumber h = linkingNumber h' := by
  have hne : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ S.carrier → q ∈ S.carrier →
      p ≠ S.pushOff ε q := fun hp hq e => hε _ hq (e ▸ hp)
  have h₁ : AreDisjointLoops
      (fun t => (a (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => S.pushOff ε (b' (Circle.exp (2 * Real.pi * t))) :=
    ⟨h.contDiff_left, h'.contDiff_right, h.periodic_left, h'.periodic_right,
      fun s t => hne (a _).2 (b' _).2⟩
  have e₁ : linkingNumber h = linkingNumber h₁ :=
    (linkingWith_eq_of_representsLoop h.contDiff_left h.periodic_left (S.pushOffMap ε)
      (fun z s => hne (a _).2 z.2) hb h).symm.trans
    (linkingWith_eq_of_representsLoop h.contDiff_left h.periodic_left (S.pushOffMap ε)
      (fun z s => hne (a _).2 z.2) hb' h₁)
  have e₂ : linkingNumber h₁.symm = linkingNumber h'.symm :=
    (linkingWith_eq_of_representsLoop h'.contDiff_right h'.periodic_right S.inclusion
      (fun z s e => hne z.2 (b' _).2 e.symm) ha h₁.symm).symm.trans
    (linkingWith_eq_of_representsLoop h'.contDiff_right h'.periodic_right S.inclusion
      (fun z s e => hne z.2 (b' _).2 e.symm) ha' h'.symm)
  rw [e₁, ← Canon.linkingNumber_comm h₁, e₂, Canon.linkingNumber_comm h']

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (S : Canon.SeifertSurface k.toPeriodOne)
  {f : C(stereoInv '' S.carrier, ↥(stereoInv '' S.carrier)ᶜ)}

/-- The linking number in space of a closed curve of a Seifert surface with a small push-off of
another one is the official linking number in the sphere of the class of the first with the image
of the class of the second under a positive push-off. -/
theorem eventually_isLinkingNumber
    (hf : IsPositivePushOff k.toSphere (stereoInv '' S.carrier) f) {a b : C(Circle, S.carrier)}
    (ha : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ 1 fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : AreDisjointLoops
      (fun t => (a (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => S.pushOff ε (b (Circle.exp (2 * Real.pi * t))),
        IsLinkingNumber
          (curveClass ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp a))
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom f)).hom (curveClass
              ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp b)))
          (linkingNumber h) := by
  have := S.pathConnectedSpace_carrier
  obtain ⟨ν, ⟨⟨q, hq⟩, hint, hedge, hν, -⟩, hνS⟩ := exists_isOrientedSurface S
  obtain ⟨x⟩ := (inferInstance : Nonempty S.carrier)
  have hsm := fun g : FundamentalGroup S.carrier x =>
    exists_smooth_representsLoop_surface k.isClosed_carrier hint hq
      (fun p hp hpk => (hedge p hpk).not_isPlanarAt hpk hp) g
  obtain ⟨g, hg⟩ := exists_representsLoop x a
  obtain ⟨g', hg'⟩ := exists_representsLoop x b
  obtain ⟨a', ha', hga⟩ := hsm g
  obtain ⟨b', hb', hgb⟩ := hsm g'
  filter_upwards [S.eventually_pushOff_notMem, eventually_pushOff_homotopic S hf]
    with ε hε ⟨p, hp, hpf⟩
  have hne : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ S.carrier → q ∈ S.carrier →
      p ≠ S.pushOff ε q := fun hp hq e => hε _ hq (e ▸ hp)
  have hper : ∀ c : C(Circle, S.carrier), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := fun c t => by
    simp only [Circle.periodic_exp t]
  have hper' : ∀ c : C(Circle, S.carrier), Function.Periodic
      (fun t : ℝ => S.pushOff ε (c (Circle.exp t))) (2 * Real.pi) := fun c t => by
    simp only [Circle.periodic_exp t]
  have hpush : ∀ {c : C(Circle, S.carrier)},
      ContDiff ℝ 1 (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ContDiff ℝ 1 fun t : ℝ => S.pushOff ε (c (Circle.exp t)) := fun {c} hc =>
    hc.add ((S.contDiff_normal_comp hc fun t => (c _).2).const_smul ε)
  have ha₁ := ha'.of_le (m := 1) (by simp)
  have hb₁ := hpush (hb'.of_le (m := 1) (by simp))
  have hd := areDisjointLoops_comp_two_pi ha (hpush hb) (hper a) (hper' b)
    fun s t => hne (a _).2 (b _).2
  have hd' := areDisjointLoops_comp_two_pi ha₁ hb₁ (hper a') (hper' b')
    fun s t => hne (a' _).2 (b' _).2
  have hcl : ∀ {c c' : C(Circle, S.carrier)} {g : FundamentalGroup S.carrier x},
      RepresentsLoop g c → RepresentsLoop g c' →
      curveClass ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp c') =
        curveClass ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp c) :=
    fun hc hc' => by
      rw [← homologyMap_curveClass, ← homologyMap_curveClass, curveClass_eq_hurewicz hc,
        curveClass_eq_hurewicz hc']
  refine ⟨hd, ?_⟩
  rw [linkingNumber_pushOff_eq_of_representsLoop S hg hga hg' hgb hε hd hd',
    linkingNumber_comp_two_pi ha₁ hb₁ (hper a') (hper' b') fun s t => hne (a' _).2 (b' _).2]
  refine .of_curves disjoint_compl_right (LinearIsometryEquiv.refl ℝ _) _ _
    ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp a') (p.comp b')
    LinearMap.det_id ha' ?_ (fun s => rfl) (fun s => congrArg Subtype.val (hp _)) ?_ ?_ rfl
  · convert hb'.add ((hν.comp hb').const_smul ε) using 2 with t
    exact congrArg (_ + ε • ·) (hνS (b' _).2).symm
  · exact hcl hg hga
  · rw [← hcl hg' hgb, homologyMap_curveClass]
    exact curveClass_eq_of_homotopic (hpf.comp (.refl b'))

/-- **Linking numbers on a surface agree**: for continuously differentiable closed curves of a
Seifert surface of a knot and every official positive push-off, a matrix contains the linking
numbers of the curves with their push-offs in the sense of `Canon.SeifertSurface.HasLinkingMatrix`
exactly when it contains the official linking numbers of the classes of the curves with their images
under the push-off. -/
theorem hasLinkingMatrix_iff_isLinkingNumber
    (hf : IsPositivePushOff k.toSphere (stereoInv '' S.carrier) f) {r : ℕ}
    {c : Fin r → C(Circle, S.carrier)}
    (hc : ∀ i, ContDiff ℝ 1 fun t : ℝ => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (A : Matrix (Fin r) (Fin r) ℤ) :
    S.HasLinkingMatrix (fun i t => c i (Circle.exp (2 * Real.pi * t))) A ↔
      ∀ i j, IsLinkingNumber
        (curveClass ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp (c i)))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom f)).hom (curveClass
            ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp (c j))))
        (A i j) := by
  refine forall₂_congr fun i j => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ε, ⟨h₁, e⟩, h₂, hl⟩ := (h.and (eventually_isLinkingNumber S hf (hc i) (hc j))).exists
    exact e ▸ hl
  · filter_upwards [eventually_isLinkingNumber S hf (hc i) (hc j)] with ε ⟨h', hl⟩
    exact ⟨h', hl.unique h⟩

/-- **Seifert matrices in a basis agree**: for continuously differentiable closed curves of a
Seifert surface of a knot whose classes are a basis of the first homology, the matrices in the sense
of `Canon.SeifertSurface.HasLinkingMatrix` are the official Seifert matrices of the surface in this
basis, with every positive push-off. -/
theorem hasLinkingMatrix_iff_isSeifertMatrixInBasis
    (hf : IsPositivePushOff k.toSphere (stereoInv '' S.carrier) f) {r : ℕ}
    {c : Fin r → C(Circle, S.carrier)}
    (hc : ∀ i, ContDiff ℝ 1 fun t : ℝ => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (stereoInv '' S.carrier)))}
    (hd : ∀ i, curveClass
      ((toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier)).comp (c i)) = d i)
    (A : Matrix (Fin r) (Fin r) ℤ) :
    S.HasLinkingMatrix (fun i t => c i (Circle.exp (2 * Real.pi * t))) A ↔
      IsSeifertMatrixInBasis k.toSphere (stereoInv '' S.carrier) f d A := by
  rw [hasLinkingMatrix_iff_isLinkingNumber S hf hc, IsSeifertMatrixInBasis, and_iff_right hf]
  simp only [hd]

end Published2.Links.Seifert

/-
Exteriors of links in the 3-sphere as pieces with torus ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.Kirby.BraidExterior.MeridianClass

/-!
# Exteriors of links as pieces

The complement of a link in the 3-sphere with a tube is a piece with torus ends.  A class of it
is given by its values on the meridians; it is admissible when none of them is zero.  Tubes with
the same exterior give pieces identified by an orientation-preserving diffeomorphism, which on
the outer halves of the ends is a shear of the tori fixing the meridians.

* `Knot.Tube.pieceMeridian`: the class of a meridian in the piece.
* `Knot.Tube.existsUnique_hom_pieceMeridian`, `Knot.Tube.isAdmissible_of_pieceMeridian`: the
  classes and their admissibility.
* `Knot.Tube.SameExterior.exists_piece_diffeomorph`: the identification.
-/

open scoped Manifold ContDiff
open Metric Set SingularHomology SeibergWitten.TorsionSide

noncomputable section

namespace Knot.Tube

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

variable {n m : ℕ} {L : Link (𝓡 3) S3 n} {L' : Link (𝓡 3) S3 m}

/-- The class of a meridian in the complement of the link, as a piece. -/
def pieceMeridian (T : Tube L) (i : Fin n) : (linkPiece T o3).H :=
  (linkPiece T o3).classMap (integralH1.map T.exteriorInclusion (T.meridianH1 i))

/-- The meridian is the second circle of the torus of the end. -/
theorem pieceMeridian_eq (T : Tube L) (i : Fin n) :
    T.pieceMeridian i = (linkPiece T o3).classMap (integralH1.map ((linkPiece T o3).torus i)
      (integralH1.map ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle))
        integralH1.circleGenerator)) := by
  rw [pieceMeridian, meridianH1, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  have h : T.exteriorInclusion.comp (T.exteriorMeridian i) =
      ((linkPiece T o3).torus i).comp
        ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)) :=
    ContinuousMap.ext fun z => Subtype.ext <| by
      show T i (0, (z : ℂ)) = punctMap T i (((1 : Circle), z), 0)
      simp [punctMap]
  rw [h]
  rfl

/-- **Classes of the piece**: exactly one takes given values on the meridians. -/
theorem existsUnique_hom_pieceMeridian (T : Tube L) (a : Fin n → ℤ) :
    ∃! c : (linkPiece T o3).H →+ ℤ, ∀ i, c (T.pieceMeridian i) = a i := by
  obtain ⟨c, hc, huniq⟩ := T.existsUnique_hom_meridianH1 a
  have hρ : ∀ x, integralH1.map T.exteriorRetraction (integralH1.map T.exteriorInclusion x) =
      x := fun x => by
    rw [← integralH1.map_comp_apply,
      show T.exteriorRetraction.comp T.exteriorInclusion = ContinuousMap.id _ from
        ContinuousMap.ext T.exteriorRetraction_exteriorInclusion,
      integralH1.map_id, LinearMap.id_apply]
  let c' : integralH1 (linkPiece T o3).carrier →+ ℤ :=
    c.comp (integralH1.map T.exteriorRetraction).toAddMonoidHom
  refine ⟨QuotientAddGroup.lift _ c' fun x hx => ?_, fun i => ?_, fun d hd => ?_⟩
  · obtain ⟨k, hk, hkx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
    have h : k • c' x = 0 := by rw [← map_nsmul, hkx, map_zero]
    exact (smul_eq_zero.1 h).resolve_left hk.ne'
  · show c (integralH1.map T.exteriorRetraction _) = a i
    rw [hρ, hc]
  · refine QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id
      T.exteriorHomotopyEquiv.right_inv y
    have h := DFunLike.congr_fun (huniq ((d.comp (linkPiece T o3).classMap).comp
      (integralH1.map T.exteriorInclusion).toAddMonoidHom) hd) x
    refine h.trans ?_
    show c x = c (integralH1.map T.exteriorRetraction (integralH1.map T.exteriorInclusion x))
    rw [hρ]

/-- A class which is non-zero on every meridian is admissible, if there is a component. -/
theorem isAdmissible_of_pieceMeridian [NeZero n] (T : Tube L) (c : (linkPiece T o3).H →+ ℤ)
    (hc : ∀ i, c (T.pieceMeridian i) ≠ 0) : (linkPiece T o3).IsAdmissible c :=
  ⟨fun h => hc 0 (DFunLike.congr_fun h _),
    fun i => ⟨_, fun h => hc i ((congrArg c (T.pieceMeridian_eq i)).trans h)⟩⟩

/-- **Tubes with the same exterior give diffeomorphic pieces**: the diffeomorphism preserves
orientation, on the outer halves of the ends it shears the tori, and it carries meridians to
meridians, so it carries the classes with values on them equal along the components.  It is the
restriction of a diffeomorphism of the sphere which carries components to components. -/
theorem SameExterior.exists_piece_diffeomorph {T : Tube L} {T' : Tube L'}
    (h : T.SameExterior T') :
    ∃ (e : Fin m ≃ Fin n) (k : Fin n → ℤ)
      (F : (linkPiece T o3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (linkPiece T' o3).carrier),
      (linkPiece T o3).orientation.Preserves (linkPiece T' o3).orientation F ∧
      (∀ i (z z' : Circle) (s : ℝ), 0 ≤ s →
        F (punctEnd T (e i) ((z, z ^ k (e i) * z'), s)) = punctEnd T' i ((z, z'), s)) ∧
      (∀ i, TorusManifold.mapH ⟨F, F.continuous⟩ (T.pieceMeridian (e i)) =
        T'.pieceMeridian i) ∧
      (∃ Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, o3.Preserves o3 Φ ∧ (∀ x, (F x).1 = Φ x.1) ∧
        ∀ i t, Φ (L (e i) t) = L' i t) ∧
      Function.Bijective (TorusManifold.mapH ⟨F, F.continuous⟩) ∧
      ∀ (a : Fin n → ℤ) (c : (linkPiece T o3).H →+ ℤ) (c' : (linkPiece T' o3).H →+ ℤ),
        (∀ i, c (T.pieceMeridian i) = a i) → (∀ i, c' (T'.pieceMeridian i) = a (e i)) →
        c'.comp (TorusManifold.mapH ⟨F, F.continuous⟩) = c := by
  obtain ⟨e, k, Φ, hΦo, hΦ⟩ := h
  have hcore : ∀ i t, Φ (L (e i) t) = L' i t := fun i t => by
    rw [← (T.twist k).core, ← T'.core]
    exact hΦ i t 0 (by simp)
  have hmem : ∀ x, x ∈ L.complement ↔ Φ x ∈ L'.complement := fun x => by
    rw [Link.mem_complement, Link.mem_complement]
    refine ⟨fun hx i t he => hx (e i) t (Φ.injective ((hcore i t).trans he)),
      fun hx i t he => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact hx j t ((hcore j t).symm.trans (congrArg Φ he))
  let f : L.complement → L'.complement := fun x => ⟨Φ x, (hmem x).1 x.2⟩
  have hlf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (IsLocalDiffeomorphAt.comp (𝓡 3) S3 (Manifold.isLocalDiffeomorph_subtype_val _ x)
        (Φ.isLocalDiffeomorph x))
  have hbij : Function.Bijective f := ⟨fun x y hxy =>
    Subtype.ext (Φ.injective (congrArg Subtype.val hxy)), fun y =>
      ⟨⟨Φ.symm y, (hmem _).2 (by rw [Φ.apply_symm_apply]; exact y.2)⟩,
        Subtype.ext (Φ.apply_symm_apply y)⟩⟩
  let F := hlf.diffeomorphOfBijective hbij
  have hFc : ∀ x, ((F x : L'.complement) : S3) = Φ x := fun x => rfl
  have hpres : (o3.restrictOpens L.complement).Preserves
      (o3.restrictOpens L'.complement) f := by
    intro x
    obtain ⟨A, hA, hAo⟩ := hΦo x
    refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
    have h1 : mfderiv (𝓡 3) (𝓡 3) (Φ ∘ Subtype.val) x =
        mfderiv (𝓡 3) (𝓡 3) Φ (x : S3) := by
      rw [mfderiv_comp x (Φ.mdifferentiable (by simp) _)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
        Manifold.mfderiv_opens_subtype_val]
      rfl
    have h2 : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ f) x = mfderiv (𝓡 3) (𝓡 3) f x := by
      rw [mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (hlf.mdifferentiable (by simp) x), Manifold.mfderiv_opens_subtype_val]
      rfl
    exact (DFunLike.congr_fun (h1.symm.trans h2) v :)
  have hend : ∀ i (z z' : Circle) (s : ℝ), 0 ≤ s →
      F (punctEnd T (e i) ((z, z ^ k (e i) * z'), s)) = punctEnd T' i ((z, z'), s) := by
    intro i z z' s hs
    apply Subtype.ext
    rw [hFc, coe_punctEnd, coe_punctEnd, punctMap, punctMap,
      ← hΦ i _ _ (by rw [norm_exp_smul]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 hs))]
    refine congrArg Φ ?_
    rw [twist_apply, Circle.coe_mul, Circle.coe_zpow, mul_comm _ (Real.exp (-s) • _),
      smul_mul_assoc]
    congr 3
    rw [mul_comm ((z : ℂ) ^ k (e i)), mul_assoc ((k (e i) : ℂ)), Complex.exp_int_mul]
    congr 2
    conv_lhs => rw [← Circle.exp_arg z, Circle.coe_exp]
  have hmer : ∀ i,
      TorusManifold.mapH ⟨F, F.continuous⟩ (T.pieceMeridian (e i)) = T'.pieceMeridian i := by
    intro i
    refine congrArg (linkPiece T' o3).classMap ?_
    show integralH1.map (⟨F, F.continuous⟩ : C(L.complement, L'.complement))
      (integralH1.map T.exteriorInclusion (integralH1.map (T.exteriorMeridian (e i))
        integralH1.circleGenerator)) = _
    rw [meridianH1, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply]
    have hcomp : ((⟨F, F.continuous⟩ : C(L.complement, L'.complement)).comp
        T.exteriorInclusion).comp (T.exteriorMeridian (e i)) =
        T'.exteriorInclusion.comp (T'.exteriorMeridian i) :=
      ContinuousMap.ext fun z => Subtype.ext <| by
        show Φ (T (e i) (0, (z : ℂ))) = T' i (0, (z : ℂ))
        rw [← T.twist_apply_zero k]
        exact hΦ i 0 _ (Circle.norm_coe z).le
    rw [hcomp]
  have hinv : ∀ {E E' : TorusManifold} (g : C(E.carrier, E'.carrier))
      (g' : C(E'.carrier, E.carrier)), g'.comp g = ContinuousMap.id _ →
      ∀ x, TorusManifold.mapH g' (TorusManifold.mapH g x) = x := fun {E E'} g g' hg x => by
    obtain ⟨y, rfl⟩ := E.surjective_classMap x
    rw [TorusManifold.mapH_classMap, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
      hg, integralH1.map_id, LinearMap.id_apply]
  let g : C((linkPiece T o3).carrier, (linkPiece T' o3).carrier) := ⟨F, F.continuous⟩
  let g' : C((linkPiece T' o3).carrier, (linkPiece T o3).carrier) := ⟨F.symm, F.symm.continuous⟩
  have hbijH : Function.Bijective (TorusManifold.mapH g) :=
    Function.bijective_iff_has_inverse.2 ⟨TorusManifold.mapH g',
      hinv g g' (ContinuousMap.ext fun x => F.symm_apply_apply x),
      hinv g' g (ContinuousMap.ext fun x => F.apply_symm_apply x)⟩
  refine ⟨e, k, F, hpres, hend, hmer, ⟨Φ, hΦo, hFc, hcore⟩, hbijH, fun a c c' hc hc' => ?_⟩
  refine (T.existsUnique_hom_pieceMeridian a).unique (fun i => ?_) hc
  obtain ⟨j, rfl⟩ := e.surjective i
  exact (congrArg c' (hmer j)).trans (hc' j)

end Knot.Tube

end

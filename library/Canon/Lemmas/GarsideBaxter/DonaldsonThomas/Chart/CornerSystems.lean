/-
The actions on framed local systems read at the corners of the triangles.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.WeylGroup

/-!
# Duality, Weyl groups and rotation at the corners

Each corner of a triangulation tends to a marked point, and a framing near a marked point is the
same as the flags at the corners that tend to it.  So duality, the relative position of two framings
and the rotation are conditions on the flags at the centres of the faces, and every family of
flags at the centres that the crossings glue is that of a framing on the same local system.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.eventually_flag_rel`: from the corners to the marked points.
* `GarsideBaxter.DonaldsonThomas.exists_system_with_flags`: a framing from flags at the centres.
* `GarsideBaxter.DonaldsonThomas.isDualFlag_of_isDualSystem`,
  `GarsideBaxter.DonaldsonThomas.centreCrossing_of_isDualSystem`: the involution at the corners.
* `GarsideBaxter.DonaldsonThomas.isWeylImage_iff`,
  `GarsideBaxter.DonaldsonThomas.isRotationImage_iff`: the other two actions at the corners.
* `GarsideBaxter.DonaldsonThomas.isWeylImage_one`: the unit element.
-/

open Surface Filter Topology FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L L' : FramedLocalSystem K m P}

section FirstProperties

variable {L₁ : FramedLocalSystem K m P} {w : P → Equiv.Perm (Fin m)}

/-- A Weyl image has the same local system. -/
theorem localSystem_eq_of_isWeylImage (h : IsWeylImage w L L') :
    L'.localSystem = L.localSystem :=
  h.1

/-- Every system is an image of itself under `1`. -/
theorem isWeylImage_one (L : FramedLocalSystem K m P) : IsWeylImage 1 L L :=
  ⟨rfl, fun _ => Eventually.of_forall fun _ =>
    ⟨fun _ => rfl, fun _ => hasRelativePosition_one_iff.2 rfl⟩⟩

/-- An image under `1` is isomorphic to the system. -/
theorem isIsomorphic_of_isWeylImage_one (h : IsWeylImage 1 L L₁) : L.IsIsomorphic L₁ :=
  ⟨fun _ => 1, fun x y γ => by rw [h.1]; simp, fun p => (h.2 p).mono fun z hz => by
    rw [one_smul]
    by_cases hp : (p : M) ∈ TopManifold.boundary 2 M
    exacts [hz.1 hp, hasRelativePosition_one_iff.1 (hz.2 hp)]⟩

end FirstProperties

variable [CompactSpace M] [T2Space M]

/-- The ends of glued sides have the same marked points. -/
theorem cornerPoint_eq_of_isMate {f g : F} {k l : Fin 3} (h : T.IsMate (f, k) (g, l)) :
    cornerPoint T (f, k) = cornerPoint T (g, l + 1) ∧
      cornerPoint T (f, k + 1) = cornerPoint T (g, l) :=
  have key : ∀ {f g : F} {k l : Fin 3}, T.IsMate (f, k) (g, l) →
      cornerPoint T (f, k) = cornerPoint T (g, l + 1) := fun {f g k l} h =>
    cornerPoint_eq_of_cornerGlued ⟨by simpa [add_assoc] using h.1, by simpa [add_assoc] using h.2⟩
  ⟨key h, (key h.symm).symm⟩

/-- The flag of a marked point near it, seen from the centre of the face, is the flag at the
corner. -/
theorem eventually_flag_corner {f : F} {i : Fin 3} {G : Flag K m}
    (hG : IsCornerFlag T L f i triangleCentre G) :
    ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)),
      classTransport L.localSystem (T.faceClass f z triangleCentre) •
        L.flag (cornerPoint T (f, i)) (T.faceMap f z) = G := by
  obtain ⟨p, hp, h⟩ := isCornerFlag_iff.1 hG
  obtain rfl := eq_cornerPoint hp
  exact h.mono fun z hz => hz.symm

/-- **From the corners to the marked point**: a relation of flags that commutes with the transports
and holds at every corner at `p` holds near `p`. -/
theorem eventually_flag_rel (θ : PGL(m, K) →* PGL(m, K))
    (hθ : ∀ f x y, classTransport L'.localSystem (T.faceClass f x y) =
      θ (classTransport L.localSystem (T.faceClass f x y)))
    {R : Flag K m → Flag K m → Prop} (hR : ∀ A Φ Ψ, R Φ Ψ → R (A • Φ) (θ A • Ψ)) (p : P)
    (h : ∀ f i, cornerPoint T (f, i) = p → ∃ Φ Ψ, IsCornerFlag T L f i triangleCentre Φ ∧
      IsCornerFlag T L' f i triangleCentre Ψ ∧ R Φ Ψ) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), R (L.flag p z) (L'.flag p z) := by
  refine (eventually_exists_corner T p (s := fun f i => {x | cornerPoint T (f, i) = p →
    R (L.flag p (T.faceMap f x)) (L'.flag p (T.faceMap f x))}) fun f i => ?_).mono ?_
  · by_cases hp : cornerPoint T (f, i) = p
    · obtain ⟨Φ, Ψ, hΦ, hΨ, hr⟩ := h f i hp
      refine ((eventually_flag_corner hΦ).and (eventually_flag_corner hΨ)).mono fun z hz _ => ?_
      rw [hp, hθ] at hz
      have e := hR (classTransport L.localSystem (T.faceClass f z triangleCentre))⁻¹ _ _ hr
      rwa [map_inv, ← hz.1, ← hz.2, inv_smul_smul, inv_smul_smul] at e
    · exact Eventually.of_forall fun z hp' => absurd hp' hp
  · rintro z ⟨f, i, x, hx, rfl, hp⟩
    exact hx (eq_cornerPoint hp).symm

/-- **From the marked point to the corners.** -/
theorem rel_of_eventually_flag (θ : PGL(m, K) →* PGL(m, K))
    (hθ : ∀ f x y, classTransport L'.localSystem (T.faceClass f x y) =
      θ (classTransport L.localSystem (T.faceClass f x y)))
    {R : Flag K m → Flag K m → Prop} (hR : ∀ A Φ Ψ, R Φ Ψ → R (A • Φ) (θ A • Ψ)) {f : F}
    {i : Fin 3} (h : ∀ᶠ z in comap Subtype.val (𝓝 (cornerPoint T (f, i) : M)),
      R (L.flag (cornerPoint T (f, i)) z) (L'.flag (cornerPoint T (f, i)) z))
    {Φ Ψ : Flag K m} (hΦ : IsCornerFlag T L f i triangleCentre Φ)
    (hΨ : IsCornerFlag T L' f i triangleCentre Ψ) : R Φ Ψ := by
  have := neBot_corner i
  have ht : Tendsto (T.faceMap f) (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (cornerPoint T (f, i) : M))) :=
    tendsto_comap_iff.2 (tendsto_cornerPoint T f i)
  obtain ⟨z, hz, hzΦ, hzΨ⟩ := ((ht.eventually h).and
    ((eventually_flag_corner hΦ).and (eventually_flag_corner hΨ))).exists
  rw [hθ] at hzΨ
  simpa [hzΦ, hzΨ] using
    hR (classTransport L.localSystem (T.faceClass f z triangleCentre)) _ _ hz

omit [CompactSpace M] [T2Space M] in
/-- Systems on one local system have the same crossings. -/
theorem centreCrossing_of_localSystem_eq (h : L'.localSystem = L.localSystem)
    (q q' : F × Fin 3) : centreCrossing T L' q q' = centreCrossing T L q q' := by
  rw [centreCrossing, centreCrossing, h]

/-- **A framing from flags at the centres** on the same local system: it needs only that the
crossings glue them. -/
theorem exists_system_with_flags (L : FramedLocalSystem K m P) {G : F → Fin 3 → Flag K m}
    (hG : ∀ f g k l, T.IsMate (f, k) (g, l) →
      centreCrossing T L (f, k) (g, l) • G f k = G g (l + 1)) :
    ∃ L' : FramedLocalSystem K m P, L'.localSystem = L.localSystem ∧
      ∀ f i, IsCornerFlag T L' f i triangleCentre (G f i) := by
  classical
  choose f₀ k₀ hfk using T.side_surjective
  let σ : E → F × Fin 3 := fun e => (f₀ e, k₀ e)
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := hfk
  let A : F × Fin 3 → PGL(m, K) := fun q =>
    if h : ∃ q', T.IsMate q q' then centreCrossing T L q h.choose else 1
  have hA : ∀ {q q'}, T.IsMate q q' → A q = centreCrossing T L q q' := fun {q q'} hq => by
    have h : ∃ q', T.IsMate q q' := ⟨q', hq⟩
    simp only [A, dif_pos h, ← hq.unique h.choose_spec]
  let η : F → idealTriangle → PGL(m, K) := fun f x =>
    classTransport L.localSystem (T.faceClass f x triangleCentre)
  have hη : T.IsGauge A η := fun {f g k l x y} hq hx hy hxy => by
    rw [hA hq, ← centreCrossing_eq hq hx hy hxy, mul_assoc, ← classTransport_trans,
      T.faceClass_trans, T.faceClass_self, classTransport_refl, mul_one]
  have hglue : IsGluedFlags T A G := fun {f g k l} hq => by
    rw [hA hq]
    refine ⟨hG _ _ _ _ hq, ?_⟩
    rw [centreCrossing_inv (g, l) (f, k), inv_smul_eq_iff]
    exact (hG _ _ _ _ hq.symm).symm
  have htr : ∀ {x y : ↥((P : Set M)ᶜ)} (γ : Path x y),
      transport L.localSystem γ = transport (gluedSystem hη hglue hσ).localSystem γ := by
    intro x y γ
    rw [transport_eq_classTransport, transport_eq_classTransport]
    refine IdealTriangulation.functor_ext (T := T) (fun f x y => ?_) (Path.Homotopic.Quotient.mk γ)
    rw [classTransport_gluedSystem, ← classTransport_faceClass_symm (L := L),
      ← classTransport_trans, T.faceClass_trans]
  let L' : FramedLocalSystem K m P :=
    { localSystem := L.localSystem
      flag := (gluedSystem hη hglue hσ).flag
      flag_flat := fun p => by
        obtain ⟨U, hU, hflat⟩ := (gluedSystem hη hglue hσ).flag_flat p
        exact ⟨U, hU, fun x y γ hγ => (hflat x y γ hγ).trans (by rw [htr])⟩ }
  refine ⟨L', rfl, fun f i => ?_⟩
  obtain ⟨p, hp, h⟩ := isCornerFlag_gluedSystem hη hglue hσ f i triangleCentre
  refine ⟨p, hp, h.mono fun z hz => ?_⟩
  show _ = transport L.localSystem _ • (gluedSystem hη hglue hσ).flag p (T.faceMap f z)
  rw [htr, ← hz]
  show G f i = (classTransport L.localSystem (T.faceClass f triangleCentre triangleCentre))⁻¹ •
    G f i
  rw [T.faceClass_self, classTransport_refl, inv_one, one_smul]

omit [CompactSpace M] [T2Space M] in
/-- The transports of a dual system. -/
theorem classTransport_of_isDualSystem (h : IsDualSystem L L') {x y : ↥((P : Set M)ᶜ)}
    (φ : Path.Homotopic.Quotient x y) :
    classTransport L'.localSystem φ = contragredient (classTransport L.localSystem φ) := by
  induction φ using Path.Homotopic.Quotient.ind with
  | mk γ => exact h.1 x y γ

/-- **The flags at the corners of a dual system are the dual flags.** -/
theorem isDualFlag_of_isDualSystem (h : IsDualSystem L L') {f : F} {i : Fin 3} {Φ Ψ : Flag K m}
    (hΦ : IsCornerFlag T L f i triangleCentre Φ) (hΨ : IsCornerFlag T L' f i triangleCentre Ψ) :
    IsDualFlag Φ Ψ :=
  rel_of_eventually_flag contragredient (fun _ _ _ => classTransport_of_isDualSystem h _)
    (fun A _ _ hd => hd.smul A) (h.2 _) hΦ hΨ

omit [CompactSpace M] [T2Space M] in
/-- **The crossings of a dual system are the contragredient ones.** -/
theorem centreCrossing_of_isDualSystem (h : IsDualSystem L L') (q q' : F × Fin 3) :
    centreCrossing T L' q q' = contragredient (centreCrossing T L q q') := by
  simp only [centreCrossing, classTransport_of_isDualSystem h, map_mul]

variable {G G' : F → Fin 3 → Flag K m}

/-- **The Weyl group at the corners.** -/
theorem isWeylImage_iff (w : P → Equiv.Perm (Fin m))
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (G' f i)) :
    IsWeylImage w L L' ↔ L'.localSystem = L.localSystem ∧ ∀ f i,
      ((cornerPoint T (f, i) : M) ∈ TopManifold.boundary 2 M → G' f i = G f i) ∧
      ((cornerPoint T (f, i) : M) ∉ TopManifold.boundary 2 M →
        HasRelativePosition (G f i) (G' f i) (w (cornerPoint T (f, i)))) := by
  refine and_congr_right fun hls => ?_
  have hθ : ∀ f x y, classTransport L'.localSystem (T.faceClass f x y) =
      MonoidHom.id _ (classTransport L.localSystem (T.faceClass f x y)) := fun f x y => by
    rw [hls]; rfl
  let R : P → Flag K m → Flag K m → Prop := fun p Φ Ψ =>
    ((p : M) ∈ TopManifold.boundary 2 M → Ψ = Φ) ∧
      ((p : M) ∉ TopManifold.boundary 2 M → HasRelativePosition Φ Ψ (w p))
  have hR : ∀ p A Φ Ψ, R p Φ Ψ → R p (A • Φ) (A • Ψ) := fun p A Φ Ψ h =>
    ⟨fun hb => congrArg (A • ·) (h.1 hb), fun hb => (h.2 hb).smul A⟩
  refine ⟨fun h f i => rel_of_eventually_flag (R := R _) _ hθ (hR _) (h _) (hG f i) (hG' f i),
    fun h p => eventually_flag_rel (R := R p) _ hθ (hR p) p ?_⟩
  rintro f i rfl
  exact ⟨_, _, hG f i, hG' f i, h f i⟩

/-- **The rotation at the corners.** -/
theorem isRotationImage_iff (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (G' f i)) :
    IsRotationImage T L L' ↔ L'.localSystem = L.localSystem ∧
      (∀ f i, (cornerPoint T (f, i) : M) ∉ TopManifold.boundary 2 M → G' f i = G f i) ∧
      ∀ f k, T.IsBoundaryEdge (T.side f k) → G' f k = G f (k + 1) := by
  refine and_congr_right fun hls => and_congr ?_ ?_
  · have hθ : ∀ f x y, classTransport L'.localSystem (T.faceClass f x y) =
        MonoidHom.id _ (classTransport L.localSystem (T.faceClass f x y)) := fun f x y => by
      rw [hls]; rfl
    have hR : ∀ (A : PGL(m, K)) (Φ Ψ : Flag K m), Ψ = Φ → A • Ψ = A • Φ :=
      fun A _ _ h => congrArg (A • ·) h
    refine ⟨fun h f i hi => rel_of_eventually_flag (R := fun Φ Ψ => Ψ = Φ) _ hθ hR (h _ hi)
      (hG f i) (hG' f i), fun h p hp => eventually_flag_rel (R := fun Φ Ψ => Ψ = Φ) _ hθ hR p ?_⟩
    rintro f i rfl
    exact ⟨_, _, hG f i, hG' f i, h f i hp⟩
  · refine forall₂_congr fun f k => forall_congr' fun _ => ⟨?_, fun e =>
      ⟨_, (hG f (k + 1)).move _, hls ▸ e ▸ (hG' f k).move (triangleMid k)⟩⟩
    rintro ⟨Φ, h1, h2⟩
    have e := (h2.unique ((hG' f k).move _)).symm.trans (h1.unique ((hG f (k + 1)).move _))
    rw [hls] at e
    exact smul_left_cancel _ e

end GarsideBaxter.DonaldsonThomas

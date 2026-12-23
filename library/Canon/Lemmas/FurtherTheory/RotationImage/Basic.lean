/-
Uniqueness and invertibility of the rotation of the special points.
-/
import Canon.Lemmas.FockGoncharov.Equivariance
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.BoundaryCorners
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.WeylImage

/-!
# The rotation on isomorphism classes

The rotation images of a framed local system agree at every corner, so there is one up to
isomorphism, also of isomorphic systems.  The mirror image of the triangulation inverts the
rotation, so the rotation is a bijection of isomorphism classes.

## Main results

* `FurtherTheory.RotationImage.cornerFlags_unique`: a framing is fixed by its flags at the
  punctures and at the starts of the boundary intervals.
* `FurtherTheory.RotationImage.isIsomorphic_of_isRotationImage`: one image on classes.
* `FurtherTheory.RotationImage.isRotationImage_relabel`: the names of the edges play no role.
* `FurtherTheory.RotationImage.isRotationImage_mirrored`: the opposite orientation inverts it.
-/

open Surface Filter Topology FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups Manifold

noncomputable section

namespace FurtherTheory.RotationImage

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- Renaming the edges keeps the rotation images. -/
theorem isRotationImage_relabel {E' : Type*} (σ : E ≃ E') (L L' : FramedLocalSystem K m P) :
    IsRotationImage (T.relabel σ) L L' ↔ IsRotationImage T L L' := by
  have hb : ∀ f k, (T.relabel σ).IsBoundaryEdge ((T.relabel σ).side f k) ↔
      T.IsBoundaryEdge (T.side f k) := fun f k => by
    exact existsUnique_congr fun q => σ.apply_eq_iff_eq
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun f k =>
    imp_congr (hb f k) Iff.rfl

/-! ### The mirror image -/

/-- The mirror image exchanges the corners `0` and `1`. -/
theorem isCornerFlag_mirrored_iff (L : FramedLocalSystem K m P) (f : F) (i : Fin 3)
    (y : idealTriangle) (G : Flag K m) :
    IsCornerFlag T.mirrored L f (Equiv.swap 0 1 i) (IdealTriangulation.mirror y) G ↔
      IsCornerFlag T L f i y G := by
  set r := IdealTriangulation.mirror
  have hr : ∀ j : Fin 3, Tendsto r (comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (Pi.single (Equiv.swap 0 1 j) 1 : Fin 3 → ℝ))) := fun j => by
    refine tendsto_comap_iff.2 ?_
    have hc : Continuous fun (v : Fin 3 → ℝ) (a : Fin 3) => v (Equiv.swap 0 1 a) :=
      continuous_pi fun a => continuous_apply _
    have h := (hc.tendsto (Pi.single j 1)).comp
      (tendsto_comap (f := (Subtype.val : idealTriangle → Fin 3 → ℝ)))
    have e : (fun a => (Pi.single j 1 : Fin 3 → ℝ) (Equiv.swap 0 1 a)) =
        Pi.single (Equiv.swap 0 1 j) 1 := funext fun a => by
      fin_cases j <;> fin_cases a <;> simp +decide [Equiv.swap_apply_def]
    rw [← e]
    exact h
  have hval : ∀ z (p : P), transport L.localSystem
        ((trianglePath (r z) (r y)).map (T.mirrored.faceC f).continuous) •
          L.flag p (T.mirrored.faceMap f (r z)) =
      transport L.localSystem ((trianglePath z y).map (T.faceC f).continuous) •
          L.flag p (T.faceMap f z) := fun z p => by
    have he : ∀ w, T.mirrored.faceMap f (r w) = T.faceMap f w := fun w =>
      congrArg (T.faceMap f) (IdealTriangulation.mirror_mirror w)
    refine congrArg₂ (· • ·) (transport_eq_of_forall L.localSystem _ _ (he z) (he y) fun t => ?_)
      (congrArg (L.flag p) (he z))
    show T.mirrored.faceMap f (trianglePath (r z) (r y) t) = T.faceMap f (trianglePath z y t)
    rw [← he]
    exact congrArg _ (Subtype.ext rfl)
  constructor
  · rintro ⟨p, hp, hG⟩
    refine ⟨p, (hp.comp (hr i)).congr fun z => ?_, ((hr i).eventually hG).mono fun z hz => ?_⟩
    · exact congrArg (fun w => (T.faceMap f w : M)) (IdealTriangulation.mirror_mirror z)
    · exact hz.trans (hval z p)
  · rintro ⟨p, hp, hG⟩
    have hr' := hr (Equiv.swap 0 1 i)
    rw [Equiv.swap_apply_self] at hr'
    refine ⟨p, (hp.comp hr').congr fun z => rfl, (hr'.eventually hG).mono fun z hz => ?_⟩
    have := hval (r z) p
    rw [IdealTriangulation.mirror_mirror] at this
    exact hz.trans this.symm

/-- The boundary sides of the mirror image. -/
theorem isBoundaryEdge_mirrored_iff (f : F) (k : Fin 3) :
    T.mirrored.IsBoundaryEdge (T.mirrored.side f k) ↔ T.IsBoundaryEdge (T.side f (-k)) :=
  ((Equiv.refl F).prodCongr (Equiv.neg (Fin 3))).existsUnique_congr fun {_} => Iff.rfl

/-- The middles of the sides correspond. -/
theorem mirror_triangleMid (k : Fin 3) :
    IdealTriangulation.mirror (triangleMid (-k)) = triangleMid k := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases k <;> fin_cases i <;>
    simp +decide [triangleMid, sideAt] <;> norm_num

/-- Read on the mirror image, a side has its two ends exchanged. -/
theorem isCornerFlag_mirrored_side (X : FramedLocalSystem K m P) (f : F) (k : Fin 3)
    (G : Flag K m) :
    (IsCornerFlag T.mirrored X f (k + 1) (triangleMid k) G ↔
      IsCornerFlag T X f (-k) (triangleMid (-k)) G) ∧
    (IsCornerFlag T.mirrored X f k (triangleMid k) G ↔
      IsCornerFlag T X f (-k + 1) (triangleMid (-k)) G) := by
  have hk : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 ∧
      Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide
  rw [← isCornerFlag_mirrored_iff X f (-k) (triangleMid (-k)) G,
    ← isCornerFlag_mirrored_iff X f (-k + 1) (triangleMid (-k)) G, (hk k).1, (hk k).2,
    mirror_triangleMid]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The opposite orientation inverts the rotation.** -/
theorem isRotationImage_mirrored (L L' : FramedLocalSystem K m P) :
    IsRotationImage T.mirrored L' L ↔ IsRotationImage T L L' := by
  refine and_congr eq_comm (and_congr (forall₂_congr fun p _ => eventually_congr
    (Eventually.of_forall fun z => eq_comm)) ⟨fun h f k hf => ?_, fun h f k hf => ?_⟩)
  · obtain ⟨G, h1, h2⟩ := h f (-k) ((isBoundaryEdge_mirrored_iff f (-k)).2 (by rwa [neg_neg]))
    have a := (isCornerFlag_mirrored_side L' f (-k) G).1.1 h1
    have b := (isCornerFlag_mirrored_side L f (-k) G).2.1 h2
    rw [neg_neg] at a b
    exact ⟨G, b, a⟩
  · obtain ⟨G, h1, h2⟩ := h f (-k) ((isBoundaryEdge_mirrored_iff f k).1 hf)
    exact ⟨G, (isCornerFlag_mirrored_side L' f k G).1.2 h2,
      (isCornerFlag_mirrored_side L f k G).2.2 h1⟩

/-- **The opposite orientation inverts the rotation at a component.** -/
theorem isComponentRotationImage_mirrored (x : M) (L L' : FramedLocalSystem K m P) :
    IsComponentRotationImage T.mirrored x L' L ↔ IsComponentRotationImage T x L L' := by
  have hmid : ∀ (f : F) (k : Fin 3),
      T.mirrored.faceMap f (triangleMid k) = T.faceMap f (triangleMid (-k)) := fun f k => by
    rw [IdealTriangulation.mirrored_faceMap, ← mirror_triangleMid k,
      IdealTriangulation.mirror_mirror]
  refine and_congr eq_comm (and_congr (forall₂_congr fun p _ => eventually_congr
    (Eventually.of_forall fun z => eq_comm)) ⟨fun h f k hf hc => ?_, fun h f k hf hc => ?_⟩)
  · obtain ⟨G, h1, h2⟩ := h f (-k) ((isBoundaryEdge_mirrored_iff f (-k)).2 (by rwa [neg_neg]))
      (by rwa [hmid, neg_neg])
    have a := (isCornerFlag_mirrored_side L' f (-k) G).1.1 h1
    have b := (isCornerFlag_mirrored_side L f (-k) G).2.1 h2
    rw [neg_neg] at a b
    exact ⟨G, b, a⟩
  · obtain ⟨G, h1, h2⟩ := h f (-k) ((isBoundaryEdge_mirrored_iff f k).1 hf) (hmid f k ▸ hc)
    exact ⟨G, (isCornerFlag_mirrored_side L' f k G).1.2 h2,
      (isCornerFlag_mirrored_side L f k G).2.2 h1⟩

/-! ### Uniqueness -/

variable [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {L L' L₂ L₂' : FramedLocalSystem K m P}

/-- **A framing is fixed by its flags at the punctures and at the starts of the boundary
intervals**: two families of flags that the crossings glue and that agree there are equal. -/
theorem cornerFlags_unique {G G' : F → Fin 3 → Flag K m}
    (hG : ∀ f g k l, T.IsMate (f, k) (g, l) →
      centreCrossing T L (f, k) (g, l) • G f k = G g (l + 1))
    (hG' : ∀ f g k l, T.IsMate (f, k) (g, l) →
      centreCrossing T L (f, k) (g, l) • G' f k = G' g (l + 1))
    (hpt : ∀ f i, (cornerPoint T (f, i) : M) ∉ TopManifold.boundary 2 M → G f i = G' f i)
    (hbd : ∀ f k, T.IsBoundaryEdge (T.side f k) → G f k = G' f k) : G = G' := by
  suffices h : ∀ q : F × Fin 3, G q.1 q.2 = G' q.1 q.2 from funext₂ fun f i => h (f, i)
  intro q
  induction q using wellFounded_boundaryStep.induction (r := BoundaryStep T) with
  | h q ih =>
    obtain ⟨f, k⟩ := q
    by_cases hp : (cornerPoint T (f, k) : M) ∈ TopManifold.boundary 2 M
    · by_cases hm : ∃ q', T.IsMate (f, k) q'
      · obtain ⟨⟨g, l⟩, hm⟩ := hm
        refine smul_left_cancel (centreCrossing T L (f, k) (g, l)) ?_
        rw [hG _ _ _ _ hm, hG' _ _ _ _ hm]
        exact ih (g, l + 1)
          ⟨⟨by simpa [add_assoc] using hm.1, by simpa [add_assoc] using hm.2⟩, hp⟩
      · exact hbd f k (isBoundaryEdge_side_iff.2 hm)
    · exact hpt f k hp

/-- **An isomorphism passes to new framings** that agree through it at the punctures and at the
starts of the boundary intervals. -/
theorem isIsomorphic_of_starts {η : ↥((P : Set M)ᶜ) → PGL(m, K)} (hη : L.IsIsomorphism L₂ η)
    (hls : L'.localSystem = L.localSystem) (hls₂ : L₂'.localSystem = L₂.localSystem)
    {G' H' : F → Fin 3 → Flag K m} (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (G' f i))
    (hH' : ∀ f i, IsCornerFlag T L₂' f i triangleCentre (H' f i))
    (hpt : ∀ f i, (cornerPoint T (f, i) : M) ∉ TopManifold.boundary 2 M →
      H' f i = η (T.faceMap f triangleCentre) • G' f i)
    (hbd : ∀ f k, T.IsBoundaryEdge (T.side f k) →
      H' f k = η (T.faceMap f triangleCentre) • G' f k) : L'.IsIsomorphic L₂' := by
  have htr : ∀ f x y, classTransport L₂.localSystem (T.faceClass f x y) =
      η (T.faceMap f y) * classTransport L.localSystem (T.faceClass f x y) *
        (η (T.faceMap f x))⁻¹ := fun f x y => hη.1 _ _ _
  have hcross : ∀ f g k l, T.IsMate (f, k) (g, l) →
      centreCrossing T L₂ (f, k) (g, l) = η (T.faceMap g triangleCentre) *
        centreCrossing T L (f, k) (g, l) * (η (T.faceMap f triangleCentre))⁻¹ :=
    fun f g k l hm => by
    have e : η (T.faceMap g (triangleMid l)) = η (T.faceMap f (triangleMid k)) :=
      congrArg η (T.sideMid_eq hm.1 hm.2).symm
    rw [centreCrossing, centreCrossing, htr, htr, e]
    group
  have e : H' = fun f i => η (T.faceMap f triangleCentre) • G' f i := by
    refine cornerFlags_unique (T := T) (L := L₂) (fun f g k l hm => ?_) (fun f g k l hm => ?_)
      hpt hbd
    · rw [← centreCrossing_of_localSystem_eq hls₂]
      exact centreCrossing_smul hH' hm
    · rw [hcross f g k l hm, smul_smul, inv_mul_cancel_right, mul_smul,
        ← centreCrossing_of_localSystem_eq hls]
      exact congrArg _ (centreCrossing_smul hG' hm)
  refine ⟨η, isIsomorphism_of_faces η (fun f x y => ?_) fun f i => ⟨_, hG' f i, ?_⟩⟩
  · rw [hls, hls₂]
    exact htr f x y
  · rw [← congrFun (congrFun e f) i]
    exact hH' f i

/-- **One rotation image on isomorphism classes**: images of isomorphic systems are isomorphic. -/
theorem isIsomorphic_of_isRotationImage (h : IsRotationImage T L L')
    (h₂ : IsRotationImage T L₂ L₂') (hi : L.IsIsomorphic L₂) : L'.IsIsomorphic L₂' := by
  obtain ⟨η, hη⟩ := hi
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  choose G' hG' using fun f i => exists_isCornerFlag T L' f i triangleCentre
  choose H hH using fun f i => exists_isCornerFlag T L₂ f i triangleCentre
  choose H' hH' using fun f i => exists_isCornerFlag T L₂' f i triangleCentre
  obtain ⟨hls, hpt, hbd⟩ := (isRotationImage_iff hG hG').1 h
  obtain ⟨hls₂, hpt₂, hbd₂⟩ := (isRotationImage_iff hH hH').1 h₂
  have hH0 : ∀ f i, H f i = η (T.faceMap f triangleCentre) • G f i := fun f i =>
    (hH f i).unique ((hG f i).map hη)
  exact isIsomorphic_of_starts hη hls hls₂ hG' hH'
    (fun f i hi => by rw [hpt₂ f i hi, hH0, hpt f i hi])
    fun f k hk => by rw [hbd₂ f k hk, hH0, hbd f k hk]

/-- **The rotation is invertible**: every system is a rotation image. -/
theorem exists_isRotationImage_preimage (L' : FramedLocalSystem K m P) :
    ∃ L, IsRotationImage T L L' := by
  obtain ⟨L, hL⟩ := exists_isRotationImage T.mirrored L'
  exact ⟨L, (isRotationImage_mirrored L L').1 hL⟩

/-- Systems with isomorphic images are isomorphic. -/
theorem isIsomorphic_of_isRotationImage_right (h : IsRotationImage T L L')
    (h₂ : IsRotationImage T L₂ L₂') (hi : L'.IsIsomorphic L₂') : L.IsIsomorphic L₂ :=
  isIsomorphic_of_isRotationImage ((isRotationImage_mirrored L L').2 h)
    ((isRotationImage_mirrored L₂ L₂').2 h₂) hi

end FurtherTheory.RotationImage

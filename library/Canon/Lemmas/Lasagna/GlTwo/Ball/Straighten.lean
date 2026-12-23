/-
The product of two links that a diffeomorphism of the sphere separates.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Carried
import Canon.Lemmas.Lasagna.GlTwo.Natural.IsNatural

/-!
# Products along straightening diffeomorphisms

If an orientation-preserving diffeomorphism of the sphere puts two links of space on the two sides
of the plane `x₀ = 0`, the product of separated links gives a product for them.  It is natural in
cobordisms, covariant in diffeomorphisms and constant in families.

## Main definitions and results

* `Lasagna.GlTwo.Straightens`, `SphereTheory.prodAlong`, `SphereTheory.act_prodAlong`;
* `SphereTheory.map_prodAlong`: naturality;
* `SphereTheory.act_prodAlong_trans`: covariance;
* `SphereTheory.act_mul_of_family`, `SphereTheory.prodAlong_eq_of_family`: families.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {L K L' K' : SpaceLink}

/-- A link on a piece. -/
abbrev SpaceLink.union (L K : SpaceLink) (h : ∀ i j s t, L.2 i s ≠ K.2 j t) : SpaceLink :=
  ⟨L.1 + K.1, L.2.append K.2 h⟩

theorem RoundLink.IsImage.comp {f g : S3 → S3} {X Y Z : RoundLink} (h : RoundLink.IsImage f X Y)
    (h' : RoundLink.IsImage g Y Z) : RoundLink.IsImage (g ∘ f) X Z := by
  obtain ⟨e, θ, hθ⟩ := h
  obtain ⟨e', θ', hθ'⟩ := h'
  refine ⟨e.trans e', fun i => θ' (e i) ∘ θ i, fun i => ⟨(hθ' _).1.comp (hθ i).1, fun t => ?_,
    fun t => ?_, fun t => ?_⟩⟩
  · rw [deriv_comp t (((hθ' _).1.differentiable (by simp)) _)
      (((hθ i).1.differentiable (by simp)) _)]
    exact mul_pos ((hθ' _).2.1 _) ((hθ i).2.1 _)
  · simp only [Function.comp_apply, (hθ i).2.2.1, (hθ' _).2.2.1]
  · simp only [Function.comp_apply, Equiv.trans_apply, (hθ i).2.2.2, (hθ' _).2.2.2]

theorem round_apply (L : SpaceLink) (i : Fin L.1) (t : ℝ) :
    L.round.2 i t = Knot.stereoInv (L.2 i t) :=
  Knot.Link.Isotopy.associatedSphereLink_coe L.2 i t

/-- Images of two links make an image of their union. -/
theorem RoundLink.IsImage.union {g : S3 → S3} (hd : ∀ i j s t, L.2 i s ≠ K.2 j t)
    (hd' : ∀ i j s t, L'.2 i s ≠ K'.2 j t) (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) :
    RoundLink.IsImage g (L.union K hd).round (L'.union K' hd').round := by
  obtain ⟨e, θ, hθ⟩ := hL
  obtain ⟨e', θ', hθ'⟩ := hK
  let E : Fin (L.1 + K.1) ≃ Fin (L'.1 + K'.1) :=
    finSumFinEquiv.symm.trans ((e.sumCongr e').trans finSumFinEquiv)
  have hl : ∀ i, E (Fin.castAdd K.1 i) = Fin.castAdd K'.1 (e i) := fun i => by simp [E]
  have hr : ∀ i, E (Fin.natAdd L.1 i) = Fin.natAdd L'.1 (e' i) := fun i => by simp [E]
  refine ⟨E, Fin.addCases θ θ', fun (i : Fin (L.1 + K.1)) => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left]
    refine ⟨(hθ j).1, (hθ j).2.1, (hθ j).2.2.1, fun t => ?_⟩
    rw [Knot.Link.Isotopy.associatedSphereLink_coe, Knot.Link.Isotopy.associatedSphereLink_coe, hl,
      Knot.Link.append_castAdd, Knot.Link.append_castAdd, ← round_apply, ← round_apply]
    exact (hθ j).2.2.2 t
  · simp only [Fin.addCases_right]
    refine ⟨(hθ' j).1, (hθ' j).2.1, (hθ' j).2.2.1, fun t => ?_⟩
    rw [Knot.Link.Isotopy.associatedSphereLink_coe, Knot.Link.Isotopy.associatedSphereLink_coe, hr,
      Knot.Link.append_natAdd, Knot.Link.append_natAdd, ← round_apply, ← round_apply]
    exact (hθ' j).2.2.2 t

/-- Images on the two sides of a plane make an image of the union. -/
theorem RoundLink.IsImage.join {g : S3 → S3} (hd : ∀ i j s t, L.2 i s ≠ K.2 j t)
    (h' : IsSeparated L' K') (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) :
    RoundLink.IsImage g (L.union K hd).round (L'.join K' h').round :=
  hL.union hd h'.disjoint hK

/-- Images of two separated links on the two sides of a plane make an image of their union. -/
theorem RoundLink.IsImage.join_join {g : S3 → S3} (h : IsSeparated L K)
    (h' : IsSeparated L' K') (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) :
    RoundLink.IsImage g (L.join K h).round (L'.join K' h').round :=
  hL.union h.disjoint h'.disjoint hK

/-- The points of an image. -/
theorem RoundLink.IsImage.exists_preimage {g : S3 → S3}
    (h : RoundLink.IsImage g L.round L'.round) {x : R3} (hx : x ∈ L'.2.carrier) :
    ∃ y ∈ L.2.carrier, Knot.stereoInv x = g (Knot.stereoInv y) := by
  obtain ⟨e, θ, hθ⟩ := h
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, rfl⟩ := e.surjective i
  obtain ⟨t, rfl⟩ := surjective_of_add_two_pi (hθ j).1.continuous (hθ j).2.2.1 s
  exact ⟨L.2 j t, mem_iUnion.2 ⟨j, t, rfl⟩,
    by rw [← round_apply, ← round_apply]; exact ((hθ j).2.2.2 t).symm⟩

/-- The images of the points. -/
theorem RoundLink.IsImage.exists_image_mem {g : S3 → S3}
    (h : RoundLink.IsImage g L.round L'.round) {y : R3} (hy : y ∈ L.2.carrier) :
    ∃ x ∈ L'.2.carrier, Knot.stereoInv x = g (Knot.stereoInv y) := by
  obtain ⟨e, θ, hθ⟩ := h
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  exact ⟨L'.2 (e i) (θ i t), mem_iUnion.2 ⟨_, _, rfl⟩,
    by rw [← round_apply, ← round_apply]; exact ((hθ i).2.2.2 t).symm⟩

/-- The diffeomorphism puts `L` on the negative and `K` on the positive side of `x₀ = 0`. -/
structure Straightens (φ : S3 → S3) (L K : SpaceLink) : Prop where
  /-- The first link goes to the negative side. -/
  left : ∀ y ∈ L.2.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv y) ∧ x 0 < 0
  /-- The second link goes to the positive side. -/
  right : ∀ y ∈ K.2.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv y) ∧ 0 < x 0

namespace Straightens

variable {φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

theorem ne_pole_left (h : Straightens φ L K) (i : Fin L.1) (t : ℝ) :
    φ (Knot.stereoInv (L.2 i t)) ≠ Knot.spherePole := by
  obtain ⟨x, hx, -⟩ := h.left _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  exact hx ▸ Knot.stereoInv_ne_spherePole x

theorem ne_pole_right (h : Straightens φ L K) (i : Fin K.1) (t : ℝ) :
    φ (Knot.stereoInv (K.2 i t)) ≠ Knot.spherePole := by
  obtain ⟨x, hx, -⟩ := h.right _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  exact hx ▸ Knot.stereoInv_ne_spherePole x

/-- Images of straightened links are separated. -/
theorem isSeparated {φ : S3 → S3} (h : Straightens φ L K)
    (hL : RoundLink.IsImage φ L.round L'.round) (hK : RoundLink.IsImage φ K.round K'.round) :
    IsSeparated L' K' := by
  refine ⟨0, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := hL.exists_preimage hx
    obtain ⟨x', e', h'⟩ := h.left y hy
    rwa [Knot.stereoInv_injective (e.trans e'.symm)]
  · obtain ⟨y, hy, e⟩ := hK.exists_preimage hx
    obtain ⟨x', e', h'⟩ := h.right y hy
    rwa [Knot.stereoInv_injective (e.trans e'.symm)]

/-- The image of the first link. -/
def imageLeft (h : Straightens φ L K) : SpaceLink := (exists_image φ L h.ne_pole_left).choose

theorem isImage_imageLeft (h : Straightens φ L K) :
    RoundLink.IsImage φ L.round h.imageLeft.round :=
  (exists_image φ L h.ne_pole_left).choose_spec.1

/-- The image of the second link. -/
def imageRight (h : Straightens φ L K) : SpaceLink := (exists_image φ K h.ne_pole_right).choose

theorem isImage_imageRight (h : Straightens φ L K) :
    RoundLink.IsImage φ K.round h.imageRight.round :=
  (exists_image φ K h.ne_pole_right).choose_spec.1

/-- What a composite straightens, the last straightens after the first. -/
theorem of_comp {g ψ : S3 → S3} (h : Straightens (ψ ∘ g) L K)
    (hL : RoundLink.IsImage g L.round L'.round) (hK : RoundLink.IsImage g K.round K'.round) :
    Straightens ψ L' K' := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := hL.exists_preimage hx
    rw [e]; exact h.left y hy
  · obtain ⟨y, hy, e⟩ := hK.exists_preimage hx
    rw [e]; exact h.right y hy

end Straightens

theorem isPositiveChart_congr {S : Set (R3 × ℝ)}
    {c : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    {φ ψ : ℝ × ℝ → R3 × ℝ} (h : Knot.IsPositiveChart S c V φ) (he : EqOn ψ φ V) :
    Knot.IsPositiveChart S c V ψ := by
  refine ⟨h.isOpen, h.contDiffOn.congr he, he.injOn_iff.2 h.injOn, fun V' hV' ho => ?_,
    fun q hq => ?_⟩
  · obtain ⟨U, hU, e⟩ := h.exists_isOpen_image hV' ho
    exact ⟨U, hU, ((he.mono hV').image_eq).trans e⟩
  · rw [(show ψ =ᶠ[𝓝 q] φ from eventually_of_mem (h.isOpen.mem_nhds hq) he).fderiv_eq, he hq]
    exact h.wedge_pos hq

theorem isImageCobordism_of_carried {φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L M L' M' : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} {S' : Knot.LinkCobordism L'.2 M'.2}
    (hne : ∀ p ∈ S.carrier, φ (Knot.stereoInv p.1) ≠ Knot.spherePole)
    (h : IsCarried (sweep (diffeoMotion φ) fun _ => 1) S S') : IsImageCobordism φ S S' := by
  have hread : ∀ p ∈ S.carrier,
      Knot.stereoInv (sweep (diffeoMotion φ) (fun _ => 1) p).1 = φ (Knot.stereoInv p.1) :=
    fun p hp => stereoInv_diffeoMotion (u := 1) (hne p hp)
  refine ⟨fun p hp => ⟨_, hread p hp⟩, fun x t => ?_, fun V ξ ψ hξ hψ => ?_⟩
  · rw [h.carrier]
    constructor
    · rintro ⟨⟨y, t'⟩, hy, he⟩
      obtain ⟨e₁, rfl : t' = t⟩ := Prod.ext_iff.1 he
      exact ⟨y, hy, (congrArg Knot.stereoInv e₁).symm.trans (hread _ hy)⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨(y, t), hy, Prod.ext (Knot.stereoInv_injective ((hread _ hy).trans e.symm)) rfl⟩
  · refine isPositiveChart_congr (h.chart V ξ hξ) fun q hq => Prod.ext ?_ (hψ q hq).1
    exact Knot.stereoInv_injective ((hψ q hq).2.trans (hread _ (hξ.mapsTo hq)).symm)

namespace SphereTheory

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- Naturality, on links of space. -/
theorem act_natural (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L M L' M' : SpaceLink} (hL : RoundLink.IsImage g L.round L'.round)
    (hM : RoundLink.IsImage g M.round M'.round) {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism L'.2 M'.2} (h : IsImageCobordism g S S') (n : ℤ) (x : A.space L n) :
    A.map S' n (B.act g hg L L' hL n x) = B.act g hg M M' hM n (A.map S n x) := by
  simpa [act] using B.isNatural g hg L M L' M' hL hM S S' h n ((B.chart L n).symm x)

/-- The product of two links that `φ` straightens. -/
def prodAlong (φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)
    (hd : ∀ i j s t, L.2 i s ≠ K.2 j t) (hs : Straightens φ L K) {a b c : ℤ} (hc : a + b = c) :
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.union K hd) c :=
  ((P.mul (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight) hc).compl₁₂
    (B.act φ hφ L _ hs.isImage_imageLeft a).toLinearMap
    (B.act φ hφ K _ hs.isImage_imageRight b).toLinearMap).compr₂
    (B.act φ hφ (L.union K hd)
      (hs.imageLeft.join hs.imageRight (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight))
      (hs.isImage_imageLeft.join hd
        (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight) hs.isImage_imageRight)
      c).symm.toLinearMap

variable {φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)

/-- Through any images: cobordisms on the two sides act on the factors. -/
theorem act_mul_natural {M N Li Ki Mi Ni : SpaceLink} {hd : ∀ i j s t, L.2 i s ≠ K.2 j t}
    {hd' : ∀ i j s t, M.2 i s ≠ N.2 j t} {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism K.2 N.2}
    {T : Knot.LinkCobordism (L.union K hd).2 (M.union N hd').2} (hT : IsUnionOf T S S')
    (hS : ∀ p ∈ S.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ x 0 < 0)
    (hS' : ∀ p ∈ S'.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ 0 < x 0)
    (hL : RoundLink.IsImage φ L.round Li.round) (hK : RoundLink.IsImage φ K.round Ki.round)
    (hM : RoundLink.IsImage φ M.round Mi.round) (hN : RoundLink.IsImage φ N.round Ni.round)
    (h : IsSeparated Li Ki) (h' : IsSeparated Mi Ni) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.act φ hφ (M.union N hd') (Mi.join Ni h') (hM.join hd' h' hN) c
      (A.map T c ((B.act φ hφ (L.union K hd) (Li.join Ki h) (hL.join hd h hK) c).symm
        (P.mul h hc (B.act φ hφ L Li hL a x) (B.act φ hφ K Ki hK b y)))) =
      P.mul h' hc (B.act φ hφ M Mi hM a (A.map S a x))
        (B.act φ hφ N Ni hN b (A.map S' b y)) := by
  have hne : ∀ p ∈ T.carrier, φ (Knot.stereoInv p.1) ≠ Knot.spherePole := by
    intro p hp
    rw [hT.1] at hp
    obtain ⟨z, hz, -⟩ | ⟨z, hz, -⟩ := hp.imp (hS p) (hS' p) <;>
      exact hz ▸ Knot.stereoInv_ne_spherePole z
  have mS : S.carrier ⊆ T.carrier := hT.1 ▸ subset_union_left
  have mS' : S'.carrier ⊆ T.carrier := hT.1 ▸ subset_union_right
  have hdisj : Disjoint S.carrier S'.carrier := disjoint_left.2 fun p hp hp' => by
    obtain ⟨z, hz, hlt⟩ := hS p hp
    obtain ⟨z', hz', hgt⟩ := hS' p hp'
    rw [Knot.stereoInv_injective (hz.trans hz'.symm)] at hlt
    exact lt_asymm hlt hgt
  have hex : ∀ {X Y X' Y' : SpaceLink} (R : Knot.LinkCobordism X.2 Y.2), R.carrier ⊆ T.carrier →
      (∀ y ∈ X.2.carrier, φ (Knot.stereoInv y) ≠ Knot.spherePole) →
      (∀ y ∈ Y.2.carrier, φ (Knot.stereoInv y) ≠ Knot.spherePole) →
      RoundLink.IsImage φ X.round X'.round → RoundLink.IsImage φ Y.round Y'.round →
        ∃ R' : Knot.LinkCobordism X'.2 Y'.2,
          IsCarried (sweep (diffeoMotion φ) fun _ => 1) R R' := fun {X Y X' Y'} R hR hX hY hX' hY' =>
    exists_carried R (G := diffeoMotion φ) contDiff_const ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
      (fun _ p hp => hne p (hR hp))
      (fun _ p hp => Motion.spaceDet_ofDiffeos_pos hφ (hne p (hR hp)))
      (fun y hy => stereoInv_diffeoMotion (hX y hy)) (fun y hy => stereoInv_diffeoMotion (hY y hy))
      hX' hY'
  have hend : ∀ {X X' : SpaceLink}, RoundLink.IsImage φ X.round X'.round →
      ∀ y ∈ X.2.carrier, φ (Knot.stereoInv y) ≠ Knot.spherePole := fun {X X'} h y hy => by
    obtain ⟨z, -, hz⟩ := h.exists_image_mem hy
    exact hz ▸ Knot.stereoInv_ne_spherePole z
  have hU : RoundLink.IsImage φ (L.union K hd).round (Li.join Ki h).round :=
    hL.join hd h hK
  have hU' : RoundLink.IsImage φ (M.union N hd').round (Mi.join Ni h').round :=
    hM.join hd' h' hN
  obtain ⟨Si, cS⟩ := hex S mS (hend hL) (hend hM) hL hM
  obtain ⟨Si', cS'⟩ := hex S' mS' (hend hK) (hend hN) hK hN
  obtain ⟨Ti, cT⟩ := hex T Subset.rfl (hend hU) (hend hU') hU hU'
  have iS := isImageCobordism_of_carried (fun p hp => hne p (mS hp)) cS
  have iS' := isImageCobordism_of_carried (fun p hp => hne p (mS' hp)) cS'
  have iT := isImageCobordism_of_carried hne cT
  rw [← B.act_natural φ hφ hU hU' iT, LinearEquiv.apply_symm_apply,
    P.mul_natural' h h' 0 Si Si' Ti (fun p hp => ?_) (fun p hp => ?_)
      (cT.isUnionOf cS cS' hT hdisj) hc, B.act_natural φ hφ hL hM iS,
    B.act_natural φ hφ hK hN iS']
  · obtain ⟨q, hq, e⟩ := (iS.2.1 p.1 p.2).1 hp
    obtain ⟨z, hz, hlt⟩ := hS _ hq
    rwa [Knot.stereoInv_injective (e.trans hz.symm)]
  · obtain ⟨q, hq, e⟩ := (iS'.2.1 p.1 p.2).1 hp
    obtain ⟨z, hz, hgt⟩ := hS' _ hq
    rwa [Knot.stereoInv_injective (e.trans hz.symm)]

variable {hd : ∀ i j s t, L.2 i s ≠ K.2 j t}

/-- Any images compute the product. -/
theorem act_prodAlong (hs : Straightens φ L K) {Li Ki : SpaceLink}
    (hL : RoundLink.IsImage φ L.round Li.round) (hK : RoundLink.IsImage φ K.round Ki.round)
    {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    B.act φ hφ (L.union K hd) (Li.join Ki (hs.isSeparated hL hK))
        (hL.join hd (hs.isSeparated hL hK) hK) c (B.prodAlong P φ hφ hd hs hc x y) =
      P.mul (hs.isSeparated hL hK) hc (B.act φ hφ L Li hL a x) (B.act φ hφ K Ki hK b y) := by
  have h := B.act_mul_natural P hφ (hd := hd) (hd' := hd) (isUnionOf_cylinder hd)
    (fun p hp => hs.left _ hp) (fun p hp => hs.right _ hp) hs.isImage_imageLeft
    hs.isImage_imageRight hL hK (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight)
    (hs.isSeparated hL hK) hc x y
  simp only [A.map_cylinder', LinearMap.id_apply] at h
  exact h

/-- **The product is natural in cobordisms that `φ` keeps on the two sides.** -/
theorem map_prodAlong {M N : SpaceLink} {hd' : ∀ i j s t, M.2 i s ≠ N.2 j t}
    (hs : Straightens φ L K) (hs' : Straightens φ M N) {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism K.2 N.2}
    {T : Knot.LinkCobordism (L.union K hd).2 (M.union N hd').2} (hT : IsUnionOf T S S')
    (hS : ∀ p ∈ S.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ x 0 < 0)
    (hS' : ∀ p ∈ S'.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ 0 < x 0)
    {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    A.map T c (B.prodAlong P φ hφ hd hs hc x y) =
      B.prodAlong P φ hφ hd' hs' hc (A.map S a x) (A.map S' b y) := by
  refine (B.act φ hφ _ _ (hs'.isImage_imageLeft.join hd' (hs'.isSeparated hs'.isImage_imageLeft
    hs'.isImage_imageRight) hs'.isImage_imageRight) c).injective ?_
  rw [B.act_prodAlong P hφ hs' hs'.isImage_imageLeft hs'.isImage_imageRight hc,
    ← B.act_mul_natural P hφ hT hS hS' hs.isImage_imageLeft hs.isImage_imageRight
      hs'.isImage_imageLeft hs'.isImage_imageRight
      (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight)
      (hs'.isSeparated hs'.isImage_imageLeft hs'.isImage_imageRight) hc]
  rfl

/-- **The product is covariant in diffeomorphisms.** -/
theorem act_prodAlong_trans {g ψ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hgψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g.trans ψ))
    (hs : Straightens (g.trans ψ) L K) (hs' : Straightens ψ L' K')
    {hd' : ∀ i j s t, L'.2 i s ≠ K'.2 j t} (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.act g hg (L.union K hd) (L'.union K' hd') (hL.union hd hd' hK) c
        (B.prodAlong P (g.trans ψ) hgψ hd hs hc x y) =
      B.prodAlong P ψ hψ hd' hs' hc (B.act g hg L L' hL a x) (B.act g hg K K' hK b y) := by
  have iL : RoundLink.IsImage (g.trans ψ) L.round hs'.imageLeft.round :=
    hL.comp hs'.isImage_imageLeft
  have iK : RoundLink.IsImage (g.trans ψ) K.round hs'.imageRight.round :=
    hK.comp hs'.isImage_imageRight
  refine (B.act ψ hψ _ _ (hs'.isImage_imageLeft.join hd' (hs'.isSeparated hs'.isImage_imageLeft
    hs'.isImage_imageRight) hs'.isImage_imageRight) c).injective ?_
  rw [B.act_prodAlong P hψ hs' hs'.isImage_imageLeft hs'.isImage_imageRight hc,
    ← B.act_trans hg hψ hgψ _ _ (iL.join hd (hs.isSeparated iL iK) iK),
    B.act_prodAlong P hgψ hs iL iK hc, B.act_trans hg hψ hgψ hL hs'.isImage_imageLeft iL,
    B.act_trans hg hψ hgψ hK hs'.isImage_imageRight iK]

/-- A family from rest acts by the map of every cobordism that has the points of its track. -/
theorem act_eq_map_track {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1))
    {L L' : SpaceLink} (hL : RoundLink.IsImage (G 1) L.round L'.round)
    (S : Knot.LinkCobordism L.2 L'.2)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔
      Knot.stereoInv x ∈ G t '' (Knot.stereoInv '' L.2.carrier)) (n : ℤ) (x : A.space L n) :
    B.act (G 1) hg L L' hL n x = A.map S n x := by
  simpa [act] using B.transport_track' G hG h0 hg L L' hL S hS n ((B.chart L n).symm x)

/-- A family from rest has tracks, carried by the motion it gives in space. -/
theorem exists_track {H : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => H q.1 q.2)
    (h0 : ∀ z, H 0 z = z)
    (hor : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (H u))
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h1 : H 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {X X' : SpaceLink} (hX : ∀ u, ∀ y ∈ X.2.carrier, (u, y) ∈ (Motion.ofDiffeos H hH).source)
    (hX' : RoundLink.IsImage g X.round X'.round) :
    ∃ S : Knot.LinkCobordism X.2 X'.2,
      IsCarried (sweep (Motion.ofDiffeos H hH) ramp) (Knot.LinkCobordism.cylinder X.2) S ∧
        ∀ n z, B.act g hg X X' hX' n z = A.map S n z := by
  subst h1
  obtain ⟨S, hS⟩ := exists_carried (L := X) (M := X) (Knot.LinkCobordism.cylinder X.2)
    (G := Motion.ofDiffeos H hH) contDiff_ramp ⟨1 / 3, by norm_num,
      fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
      fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩
    (fun u p hp => hX u p.1 hp)
    (fun u p hp => Motion.spaceDet_ofDiffeos_pos (hor u) (hX u p.1 hp))
    (g₀ := id) (g₁ := H 1) (L' := X) (M' := X')
    (fun y hy => by rw [ramp_zero, Motion.stereoInv_ofDiffeos (hX 0 y hy)]; exact h0 _)
    (fun y hy => by rw [ramp_one, Motion.stereoInv_ofDiffeos (hX 1 y hy)])
    (RoundLink.isImage_id _) hX'
  refine ⟨S, hS, fun n z => ?_⟩
  have key := B.act_eq_map_track (G := fun t => H (ramp t))
    (hH.comp ((contDiff_ramp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun z => by simp [h0]) (by simpa using hg) (L := X) (L' := X')
    (by simpa using hX') S (fun t _ w => ?_) n z
  · simpa using key
  rw [hS.carrier]
  constructor
  · rintro ⟨⟨y, t'⟩, hy, e⟩
    obtain ⟨e', rfl : t' = t⟩ := Prod.ext_iff.1 e
    exact ⟨_, mem_image_of_mem _ hy,
      ((congrArg Knot.stereoInv e').symm.trans (Motion.stereoInv_ofDiffeos (hX _ _ hy))).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
    exact ⟨(y, t), hy, Prod.ext (Knot.stereoInv_injective
      ((Motion.stereoInv_ofDiffeos (hX _ _ hy)).trans e)) rfl⟩

/-- **A family that keeps two separated links on their sides of a plane commutes with their
product.** -/
theorem act_mul_of_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hor : ∀ u ∈ Icc (0 : ℝ) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G u))
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg1 : G 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) (c₀ : ℝ)
    (hneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ L.2.carrier,
      ∃ x : R3, Knot.stereoInv x = G u (Knot.stereoInv y) ∧ x 0 < c₀)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ K.2.carrier,
      ∃ x : R3, Knot.stereoInv x = G u (Knot.stereoInv y) ∧ c₀ < x 0)
    (h : IsSeparated L K) (h' : IsSeparated L' K') (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.act g hg (L.join K h) (L'.join K' h') (hL.join_join h h' hK) c
        (P.mul h hc x y) =
      P.mul h' hc (B.act g hg L L' hL a x) (B.act g hg K K' hK b y) := by
  subst hg1
  have hI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set H : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun u => G (Real.smoothTransition u)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => H q.1 q.2 :=
    hG.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hH0 : ∀ z, H 0 z = z := fun z => by simp [H, h0]
  set M := Motion.ofDiffeos H hH
  have hsrcL : ∀ u, ∀ y ∈ L.2.carrier, (u, y) ∈ M.source := fun u y hy e => by
    obtain ⟨z, hz, -⟩ := hneg _ (hI u) y hy
    exact Knot.stereoInv_ne_spherePole z (hz.trans e)
  have hsrcK : ∀ u, ∀ y ∈ K.2.carrier, (u, y) ∈ M.source := fun u y hy e => by
    obtain ⟨z, hz, -⟩ := hpos _ (hI u) y hy
    exact Knot.stereoInv_ne_spherePole z (hz.trans e)
  have hmem : ∀ {y}, y ∈ (L.join K h).2.carrier → y ∈ L.2.carrier ∨ y ∈ K.2.carrier := fun {y} hy =>
    (Set.ext_iff.1 (isUnionOf_cylinder h.disjoint).1 (y, (0 : ℝ))).1 hy
  have hsrc : ∀ u, ∀ y ∈ (L.join K h).2.carrier, (u, y) ∈ M.source := fun u y hy =>
    (hmem hy).elim (hsrcL u y) (hsrcK u y)
  have hor' : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (H u) :=
    fun u => hor _ (hI u)
  have hH1 : H 1 = G 1 := congrArg G Real.smoothTransition.one
  have hex : ∀ {X X' : SpaceLink}, (∀ u, ∀ y ∈ X.2.carrier, (u, y) ∈ M.source) →
      ∀ hX : RoundLink.IsImage (G 1) X.round X'.round, ∃ S : Knot.LinkCobordism X.2 X'.2,
        IsCarried (sweep M ramp) (Knot.LinkCobordism.cylinder X.2) S ∧
          ∀ n z, B.act (G 1) hg X X' hX n z = A.map S n z :=
    fun hX hX' => B.exists_track hH hH0 hor' hH1 hg hX hX'
  obtain ⟨SL, cL, eL⟩ := hex hsrcL hL
  obtain ⟨SK, cK, eK⟩ := hex hsrcK hK
  obtain ⟨T, cT, eT⟩ := hex hsrc (hL.join_join h h' hK)
  have hdisj : Disjoint (Knot.LinkCobordism.cylinder L.2).carrier
      (Knot.LinkCobordism.cylinder K.2).carrier := disjoint_left.2 fun p hp hp' => by
    obtain ⟨x, hx, h₁⟩ := hneg 0 ⟨le_rfl, zero_le_one⟩ _ hp
    obtain ⟨x', hx', h₂⟩ := hpos 0 ⟨le_rfl, zero_le_one⟩ _ hp'
    rw [Knot.stereoInv_injective (hx.trans hx'.symm)] at h₁
    exact lt_asymm h₁ h₂
  rw [eT, eL, eK, P.mul_natural' h h' c₀ SL SK T (fun p hp => ?_) (fun p hp => ?_)
    (cT.isUnionOf cL cK (isUnionOf_cylinder h.disjoint) hdisj) hc]
  · rw [cL.carrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, hx, hlt⟩ := hneg _ (hI (ramp q.2)) q.1 hq
    rwa [show (sweep M ramp q).1 = x from Knot.stereoInv_injective
      ((Motion.stereoInv_ofDiffeos (hsrcL _ _ hq)).trans hx.symm)]
  · rw [cK.carrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, hx, hgt⟩ := hpos _ (hI (ramp q.2)) q.1 hq
    rwa [show (sweep M ramp q).1 = x from Knot.stereoInv_injective
      ((Motion.stereoInv_ofDiffeos (hsrcK _ _ hq)).trans hx.symm)]

/-- **Straightenings joined by a family give one product.** -/
theorem prodAlong_eq_of_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hor : ∀ u ∈ Icc (0 : ℝ) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G u))
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, Straightens (φ.trans (G u)) L K)
    {φ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (e : φ.trans (G 1) = φ')
    (hφ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ')
    (hs : Straightens φ L K) (hs' : Straightens φ' L K) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.prodAlong P φ' hφ' hd hs' hc x y = B.prodAlong P φ hφ hd hs hc x y := by
  subst e
  have iL := hs.isImage_imageLeft
  have iK := hs.isImage_imageRight
  have hg := hor 1 ⟨zero_le_one, le_rfl⟩
  have hs₁ : Straightens (G 1) hs.imageLeft hs.imageRight :=
    Straightens.of_comp (g := φ) (ψ := G 1) hs' iL iK
  have iL' := hs₁.isImage_imageLeft
  have iK' := hs₁.isImage_imageRight
  have tL : RoundLink.IsImage (φ.trans (G 1)) L.round hs₁.imageLeft.round := iL.comp iL'
  have tK : RoundLink.IsImage (φ.trans (G 1)) K.round hs₁.imageRight.round := iK.comp iK'
  have h := hs.isSeparated iL iK
  have h' := hs'.isSeparated tL tK
  refine (B.act (φ.trans (G 1)) hφ' _ _ (tL.join hd h' tK) c).injective ?_
  rw [B.act_prodAlong P hφ' hs' tL tK hc, B.act_trans hφ hg hφ' (iL.join hd h iK)
      (iL'.join_join h h' iK') (tL.join hd h' tK),
    B.act_prodAlong P hφ hs iL iK hc, B.act_trans hφ hg hφ' iL iL' tL,
    B.act_trans hφ hg hφ' iK iK' tK]
  refine (B.act_mul_of_family P hG h0 hor rfl hg 0 (fun u hu x hx => ?_) (fun u hu x hx => ?_)
    h h' iL' iK' hc _ _).symm
  · obtain ⟨y, hy, e⟩ := iL.exists_preimage hx
    rw [e]
    exact (hfam u hu).left y hy
  · obtain ⟨y, hy, e⟩ := iK.exists_preimage hx
    rw [e]
    exact (hfam u hu).right y hy

end SphereTheory

end Lasagna.GlTwo

end

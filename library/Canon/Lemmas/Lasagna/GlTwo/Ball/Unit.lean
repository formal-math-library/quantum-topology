/-
Quantum degrees, Künneth and the unit of the products for balls.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Natural

/-!
# Degrees, Künneth and unit

The products for balls add quantum degrees and give the Künneth isomorphism, as those of separated
links do, and the class of the empty link is a unit: every diffeomorphism acts on it trivially.

## Main results

* `SphereTheory.act_mem_part`, `SphereTheory.act_of_empty`;
* `SphereTheory.ballProd_mem_part`, `ballProd_bijective`, `ballProd_one`.
-/

open Set Filter
open scoped Manifold ContDiff Topology TensorProduct DirectSum

noncomputable section

namespace Lasagna.GlTwo

theorem SpaceLink.not_mem_of_empty {L : SpaceLink} (h : L.1 = 0) (x : R3) : x ∉ L.2.carrier :=
  fun hx => by
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact (Fin.cast h i).elim0

/-- An empty link is its own image under every map. -/
theorem isImage_of_empty {L : SpaceLink} (h : L.1 = 0) (g : S3 → S3) :
    RoundLink.IsImage g L.round L.round :=
  ⟨Equiv.refl _, fun _ t => t, fun i => (Fin.cast h i).elim0⟩

namespace SphereTheory

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)
  {L K : SpaceLink}

/-- The isomorphisms keep the quantum degrees. -/
theorem act_mem_part (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L' : SpaceLink} (hL : RoundLink.IsImage g L.round L'.round) (n j : ℤ) (x : A.space L n) :
    B.act g hg L L' hL n x ∈ A.part L' n j ↔ x ∈ A.part L n j := by
  have h : (A.part L n j).map (B.act g hg L L' hL n).toLinearMap = A.part L' n j := by
    rw [← B.chart_part' L' n j, ← B.transport_part' g hg _ _ hL n j, ← B.chart_part' L n j,
      ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext z
    simp [act]
  rw [← h]
  refine ⟨fun hx => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  obtain ⟨y, hy, e⟩ := hx
  rwa [← (B.act g hg L L' hL n).injective e]

/-- A diffeomorphism that fixes the pole acts trivially on the empty link. -/
theorem act_of_empty_fixed {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole) (hL0 : L.1 = 0)
    (hi : RoundLink.IsImage g L.round L.round) (n : ℤ) (x : A.space L n) :
    B.act g hg L L hi n x = x := by
  obtain ⟨G, h0, h1⟩ := exists_motion_fixed g hg hpole
  have h := B.transport_motion' g hg hpole G h0 (fun u => (h1 u).symm) L L hi
    (Knot.LinkCobordism.cylinder L.2) (fun _ _ z => ⟨fun hz => absurd hz
      (SpaceLink.not_mem_of_empty hL0 z), fun ⟨y, hy, _⟩ => absurd hy
      (SpaceLink.not_mem_of_empty hL0 y)⟩) n ((B.chart L n).symm x)
  simpa [act, A.map_cylinder'] using h

/-- A family from rest ends with a map that acts trivially on the empty link. -/
theorem act_of_empty_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1))
    (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n) :
    B.act (G 1) hg L L (isImage_of_empty hL0 _) n x = x := by
  refine (B.act_eq_map_track hG h0 hg (isImage_of_empty hL0 _)
    (Knot.LinkCobordism.cylinder L.2) (fun t _ z => ⟨fun hz => absurd hz
      (SpaceLink.not_mem_of_empty hL0 z), fun ⟨_, ⟨y, hy, _⟩, _⟩ => absurd hy
      (SpaceLink.not_mem_of_empty hL0 y)⟩) n x).trans ?_
  rw [A.map_cylinder']
  rfl

/-- The turn of the south pole acts trivially on the empty link. -/
theorem act_turn_south_of_empty (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n) :
    B.act (Pole.sphereTurn (Knot.stereoInv 0)) (Pole.preserves_sphereTurn _) L L
      (isImage_of_empty hL0 _) n x = x := by
  set Q : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t =>
    pencilTurn (Real.sin (Real.pi * t)) (Real.cos (Real.pi * t)) with hQdef
  have hab : ∀ t : ℝ, 0 < Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 := fun t => by
    rw [Real.sin_sq_add_cos_sq]; exact one_pos
  have hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => Q q.1 q.2 :=
    contMDiff_pencilTurn_family (a := fun t => Real.sin (Real.pi * t))
      (b := fun t => Real.cos (Real.pi * t))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) hab
  have hQ0 : ∀ z, Q 0 z = z := fun z => by
    simp [Q, pencilTurn_eq_refl one_pos]
  have hp : pencilPoint 0 (-1) = Knot.stereoInv 0 := by
    refine Subtype.ext ?_
    rw [coe_pencilPoint (by norm_num)]
    ext i
    fin_cases i <;> simp [Knot.stereoInv_apply]
  have hQ1 : Q 1 = Pole.sphereTurn (Knot.stereoInv 0) := by
    simp only [hQdef, mul_one, Real.sin_pi, Real.cos_pi, pencilTurn, hp]
  have key := B.act_of_empty_family hQ hQ0 (preserves_pencilTurn _ _) hL0 n x
  simp only [hQ1] at key
  exact key

/-- The turns of two points differ by a family from rest. -/
theorem act_turn_step_of_empty (v : R3) (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n)
    (h : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      ((Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv v)))) :
    B.act ((Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv v))) h
      L L (isImage_of_empty hL0 _) n x = x := by
  set R : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t =>
    (Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv (t • v)))
    with hRdef
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => Knot.stereoInv (t • v) :=
    Knot.contMDiff_stereoInv.comp (contDiff_id.smul contDiff_const).contMDiff
  have hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => R q.1 q.2 :=
    ((contMDiff_turn_family (p := fun t => Knot.stereoInv (t • v)) hp).comp
        (f := fun q : ℝ × S3 => (q.1, (Pole.sphereTurn (Knot.stereoInv 0)).symm q.2))
        (contMDiff_fst.prodMk
          ((Pole.sphereTurn (Knot.stereoInv 0)).symm.contMDiff.comp contMDiff_snd)) :)
  have hR0 : ∀ z, R 0 z = z := fun z => by simp [R]
  have hR1 : R 1 = (Pole.sphereTurn (Knot.stereoInv 0)).symm.trans
      (Pole.sphereTurn (Knot.stereoInv v)) := by
    simp only [hRdef, one_smul]
  have key := B.act_of_empty_family hR hR0 (hR1 ▸ h) hL0 n x
  simp only [hR1] at key
  exact key

/-- The turn of a point acts trivially on the empty link. -/
theorem act_turn_of_empty (a : S3) (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n) :
    B.act (Pole.sphereTurn a) (Pole.preserves_sphereTurn a) L L (isImage_of_empty hL0 _) n x = x := by
  by_cases ha : a = Knot.spherePole
  · exact B.act_of_empty_fixed _ (by rw [ha, spherePole_eq_pole, Pole.sphereTurn_pole]) hL0 _ n x
  obtain ⟨v, rfl⟩ : ∃ v, Knot.stereoInv v = a :=
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole ha⟩
  have hs := Pole.preserves_sphereTurn (Knot.stereoInv 0)
  have hR := hs.diffeomorph_symm.diffeomorph_trans (Pole.preserves_sphereTurn (Knot.stereoInv v))
  have e : Pole.sphereTurn (Knot.stereoInv v) = (Pole.sphereTurn (Knot.stereoInv 0)).trans
      ((Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv v))) :=
    Diffeomorph.ext fun z => by simp
  have key := B.act_trans hs hR (hs.diffeomorph_trans hR) (isImage_of_empty hL0 _)
    (isImage_of_empty hL0 _) (isImage_of_empty hL0 _) n x
  rw [B.act_turn_south_of_empty hL0 n x, B.act_turn_step_of_empty v hL0 n x hR] at key
  simp only [← e] at key
  exact key

/-- **Every diffeomorphism acts trivially on the empty link.** -/
theorem act_of_empty {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hL0 : L.1 = 0) (hi : RoundLink.IsImage g L.round L.round) (n : ℤ) (x : A.space L n) :
    B.act g hg L L hi n x = x := by
  set T := Pole.sphereTurn (g.symm Pole.pole)
  have hT := Pole.preserves_sphereTurn (g.symm Pole.pole)
  set g₀ := T.symm.trans g
  have hg₀ := hT.diffeomorph_symm.diffeomorph_trans hg
  have hpole : g₀ Pole.pole = Pole.pole := by
    show g (T.symm Pole.pole) = Pole.pole
    rw [show T.symm Pole.pole = g.symm Pole.pole from
      T.injective ((T.apply_symm_apply _).trans (Pole.sphereTurn_self _).symm),
      Diffeomorph.apply_symm_apply]
  have e : g = T.trans g₀ := Diffeomorph.ext fun z => by simp [g₀]
  have hcomp := hT.diffeomorph_trans hg₀
  have key : B.act (T.trans g₀) hcomp L L (isImage_of_empty hL0 _) n x = x := by
    rw [B.act_trans hT hg₀ hcomp (isImage_of_empty hL0 _) (isImage_of_empty hL0 _)
      (isImage_of_empty hL0 _), B.act_turn_of_empty (g.symm Pole.pole) hL0 n x]
    exact B.act_of_empty_fixed hg₀ hpole hL0 _ n x
  simp only [← e] at key
  exact key

variable {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ)

/-- Quantum degrees add. -/
theorem ballProd_mem_part {a b c : ℤ} (hc : a + b = c) (i j : ℤ) (x : A.space L a)
    (y : A.space K b) (hx : x ∈ A.part L a i) (hy : y ∈ A.part K b j) :
    B.ballProd P hs hc x y ∈ A.part (L.insert K hs) c (i + j) := by
  have h := hs.straightens
  refine (B.act_mem_part (ballMap o ρ hs.pos) (preserves_ballMap o hs.pos)
    (h.isImage_imageLeft.join hs.disjoint (h.isSeparated h.isImage_imageLeft h.isImage_imageRight)
      h.isImage_imageRight) c (i + j) _).1 ?_
  erw [B.act_prodAlong P (preserves_ballMap o hs.pos) h h.isImage_imageLeft h.isImage_imageRight hc]
  exact P.mul_part' _ hc i j _ _ ((B.act_mem_part _ _ _ a i x).2 hx)
    ((B.act_mem_part _ _ _ b j y).2 hy)

/-- **Künneth.** -/
theorem ballProd_bijective (c : ℤ) :
    Function.Bijective
      (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (B.ballProd P hs (add_sub_cancel a c)) :
        (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.insert K hs) c) := by
  have h := hs.straightens
  have hφ := preserves_ballMap o hs.pos
  have sep := h.isSeparated h.isImage_imageLeft h.isImage_imageRight
  set e := B.act (ballMap o ρ hs.pos) hφ (L.insert K hs) (h.imageLeft.join h.imageRight sep)
    (h.isImage_imageLeft.join hs.disjoint sep h.isImage_imageRight) c
  set f : ∀ a : ℤ, A.space L a ⊗[k] A.space K (c - a) →ₗ[k]
      A.space h.imageLeft a ⊗[k] A.space h.imageRight (c - a) := fun a =>
    (TensorProduct.congr (B.act _ hφ L _ h.isImage_imageLeft a)
      (B.act _ hφ K _ h.isImage_imageRight (c - a))).toLinearMap
  have hf : Function.Bijective (DirectSum.lmap f) :=
    ⟨(DirectSum.lmap_injective f).2 fun a => LinearEquiv.injective _,
      (DirectSum.lmap_surjective f).2 fun a => LinearEquiv.surjective _⟩
  have hcomp : (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (B.ballProd P hs (add_sub_cancel a c))) =
      e.symm.toLinearMap ∘ₗ (DirectSum.toModule k ℤ _ fun a =>
        TensorProduct.lift (P.mul sep (add_sub_cancel a c))) ∘ₗ DirectSum.lmap f := by
    refine DirectSum.linearMap_ext _ fun a => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof,
      TensorProduct.lift.tmul, f, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
    rfl
  rw [hcomp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact e.symm.bijective.comp ((P.mul_bijective' sep c).comp hf)

/-- **The class of the empty link is a unit.** -/
theorem ballProd_one (hL : L.1 = 0) {c : ℤ} (hc : 0 + c = c)
    (C : Knot.LinkCobordism K.2 (L.insert K hs).2) (hC : IsProductOver C) (y : A.space K c) :
    B.ballProd P hs hc (P.one L hL) y = A.map C c y := by
  have h := hs.straightens
  have hφ := preserves_ballMap o hs.pos
  obtain ⟨K', hK'⟩ : ∃ K' : SpaceLink, RoundLink.IsImage (ballMap o ρ hs.pos) K.round K'.round :=
    ⟨_, h.isImage_imageRight⟩
  have sep := h.isSeparated (isImage_of_empty hL _) hK'
  have hU := (isImage_of_empty hL _).join hs.disjoint sep hK'
  refine (B.act (ballMap o ρ hs.pos) hφ (L.insert K hs) (L.join K' sep) hU c).injective ?_
  refine (B.act_prodAlong P hφ h (isImage_of_empty hL _) hK' hc (P.one L hL) y).trans ?_
  rw [B.act_of_empty hφ hL _ 0 (P.one L hL)]
  have hne : ∀ p ∈ C.carrier, ballMap o ρ hs.pos (Knot.stereoInv p.1) ≠ Knot.spherePole := by
    intro p hp
    obtain ⟨z, hz, -⟩ := h.right p.1 ((hC p.2 p.1).1 hp)
    exact hz ▸ Knot.stereoInv_ne_spherePole z
  have hneK : ∀ w ∈ K.2.carrier, ballMap o ρ hs.pos (Knot.stereoInv w) ≠ Knot.spherePole :=
    fun w hw => hne (w, 0) ((hC 0 w).2 hw)
  obtain ⟨C', cC⟩ := exists_carried C (G := diffeoMotion (ballMap o ρ hs.pos)) contDiff_const
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ p hp => hne p hp)
    (fun _ p hp => Motion.spaceDet_ofDiffeos_pos hφ (hne p hp))
    (fun w hw => stereoInv_diffeoMotion (hneK w hw))
    (fun w hw => stereoInv_diffeoMotion (hneK w (by
      rcases (Set.ext_iff.1 (Knot.Link.carrier_append L.2 K.2 hs.disjoint) w).1 hw with hw | hw
      exacts [absurd hw (SpaceLink.not_mem_of_empty hL w), hw]))) hK' hU
  have iC := isImageCobordism_of_carried hne cC
  have hC' : IsProductOver C' := fun t x => by
    rw [iC.2.1]
    constructor
    · rintro ⟨w, hw, e⟩
      obtain ⟨x', hx', e'⟩ := hK'.exists_image_mem ((hC t w).1 hw)
      rwa [Knot.stereoInv_injective (e.trans e'.symm)]
    · intro hx
      obtain ⟨w, hw, e⟩ := hK'.exists_preimage hx
      exact ⟨w, (hC t w).2 hw, e⟩
  rw [P.one_mul' hL sep hc C' hC', B.act_natural _ hφ hK' hU iC]

end SphereTheory

end Lasagna.GlTwo

end

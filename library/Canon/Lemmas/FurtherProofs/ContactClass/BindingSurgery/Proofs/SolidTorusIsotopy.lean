/-
Diffeomorphisms supported in a solid torus are isotopic to the identity.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.SolidFamily
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Space

/-!
# Diffeomorphisms supported in a solid torus

A diffeomorphism of a 3-manifold with compact support in the open solid torus of a tube is isotopic
to the identity.  The open solid torus is space without an axis, an open annulus times a line, and
the diffeomorphism is isotopic to the identity there.

## Main results

* `FurtherProofs.ContactClass.exists_isotopic_transplant`: isotopies are carried to a manifold;
* `FurtherProofs.ContactClass.exists_isotopic_tube`: the isotopy in the solid torus of a tube.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]

/-- An isotopy of the identity with compact support in an open set, carried along a map that is
injective and a local diffeomorphism there. -/
theorem exists_isotopic_transplant {a : E3 → M} {W K : Set E3} (hW : IsOpen W) (ha : InjOn a W)
    (hloc : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a x) (hK : IsCompact K) (hKW : K ⊆ W)
    {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hΦK : ∀ s, ∀ x ∉ K, Φ s x = x) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsSmoothlyIsotopicRefl f ∧ (∀ x ∈ W, f (a x) = a (Φ 1 x)) ∧
      ∀ y ∉ a '' W, f y = y := by
  choose f hfa hfK using fun s => HandleCalculus.exists_transplant hW ha hloc hK hKW (Φ s) (hΦK s)
  refine ⟨f 1, .of_family (Ψ := f) ?_ (fun y => ?_) fun _ => rfl, hfa 1,
    fun y hy => hfK 1 y fun h => hy (image_mono hKW h)⟩
  · rintro ⟨s, y⟩
    by_cases hy : y ∈ a '' W
    · obtain ⟨x, hx, rfl⟩ := hy
      have hΦW : Φ s x ∈ W := by
        by_contra hn
        exact hn (((Φ s).injective (hΦK s _ fun h => hn (hKW h))).symm ▸ hx)
      have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun q : ℝ × M => (q.1, invFunOn a W q.2)) (s, a x) :=
        contMDiffAt_fst.prodMk ((HandleCalculus.isLocalDiffeomorphAt_invFunOn hW ha hx
          (hloc x hx)).contMDiffAt.comp (s, a x) contMDiffAt_snd)
      have hax : invFunOn a W (a x) = x := ha.leftInvOn_invFunOn hx
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × M => a (Φ q.1 (invFunOn a W q.2))) (s, a x) := by
        refine ContMDiffAt.comp (g := a) (s, a x) ?_ (hΦ.contMDiffAt.comp (s, a x) hb)
        show ContMDiffAt (𝓡 3) (𝓡 3) ∞ a (Φ s (invFunOn a W (a x)))
        rw [hax]
        exact (hloc _ hΦW).contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        ((HandleCalculus.isOpen_image_of_isLocalDiffeomorphAt hW hloc).mem_nhds
          (mem_image_of_mem a hx))] with q hq
      conv_lhs => rw [← invFunOn_eq hq]
      exact hfa q.1 _ (invFunOn_mem hq)
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have haK : IsClosed (a '' K) := (hK.image_of_continuousOn fun x hx =>
        (hloc x (hKW hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
      filter_upwards [continuousAt_snd.eventually (haK.isOpen_compl.mem_nhds fun h =>
        hy (image_mono hKW h))] with q hq using hfK q.1 q.2 hq
  · by_cases hy : y ∈ a '' W
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hfa 0 x hx, h0]
    · exact hfK 0 y fun h => hy (image_mono hKW h)

open FoamCat.KirbyColour.HandledUnknot in
/-- **Diffeomorphisms supported in a solid torus are isotopic to the identity.** -/
theorem exists_isotopic_tube [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (j : Fin n) {B B' : ℝ × ℂ → ℝ × ℂ} {R : ℝ}
    (hB : Knot.IsSolidFamily R fun _ => B) (hB' : Knot.IsSolidFamily R fun _ => B')
    (h : ∀ x, B' (B x) = x) (h' : ∀ x, B (B' x) = x) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsSmoothlyIsotopicRefl f ∧ (∀ x, f (T j x) = T j (B x)) ∧
      ∀ y ∉ range (T j), f y = y := by
  -- the diffeomorphism in space without an axis
  obtain ⟨Ψ, -, -, hΨ⟩ := unknotTube.exists_solidFamily 0 hB hB' (fun _ => h) fun _ => h'
  have hΨU (x) : Ψ 0 (unknotTube 0 x) = unknotTube 0 (B x) :=
    (hΨ 0 _).trans (unknotTube.solidMove_apply 0 hB 0 x)
  let U : ℝ × ℂ → E3 := unknotTube 0
  have hUo : IsOpen (range U) := (unknotTube.isOpenMap 0).isOpen_range
  let D : Set E3 := U '' (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 R)
  have hD : IsCompact D :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R)).image (unknotTube.contMDiff_self 0).continuous
  have hΨD (x) (hx : x ∉ D) : Ψ 0 x = x := by
    refine (hΨ 0 x).trans (unknotTube.solidMove_of_forall_ne 0 hB 0 fun t z hz e => hx ?_)
    have hp : Periodic (fun t => U (t, z)) (2 * Real.pi) := fun t => unknotTube.periodic 0 t z
    obtain ⟨t', ht', he⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(t', z), ⟨Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 hz⟩, he.symm.trans e⟩
  obtain ⟨r, hr⟩ := hD.exists_bound_of_continuousOn (f := fun p : E3 => p 2) (by fun_prop)
  have haxis (p) (hp : p ∈ D) (t : ℝ) : p + t • EuclideanSpace.single 2 1 ∈ range U := by
    obtain ⟨⟨s, z⟩, -, rfl⟩ := hp
    refine ⟨(s, z + t * Complex.I), ?_⟩
    ext i
    fin_cases i <;> simp [U, unknotTube_apply]
  obtain ⟨C, hCU, hC, hΨC⟩ := SmoothIsotopy.exists_isIsotopicToIdRel_slab
    (π := EuclideanSpace.proj 2) (e := EuclideanSpace.single 2 1) (w := EuclideanSpace.single 0 1)
    (by simp) (by simp) (by simp) hD hUo (c := 0) (r := max r 1) (lt_max_of_lt_right one_pos)
    (fun p hp => by simpa using Or.inl (hr p hp)) (fun p hp t _ => haxis p hp t)
    (Ψ 0).toHomeomorph hΨD
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, hK, hKU, hΦK⟩ :=
    SmoothIsotopy.isIsotopicToIdIn_of_isIsotopicToIdRel hC hUo hCU (Ψ 0) hΨC
  -- the solid torus as a subset of space
  have hUT (x y) : U x = U y ↔ T j x = T j y :=
    ⟨fun e => T.apply_eq_iff.2 ⟨rfl, (unknotTube.apply_eq_iff.1 e).2⟩,
      fun e => unknotTube.apply_eq_iff.2 ⟨rfl, (T.apply_eq_iff.1 e).2⟩⟩
  let a : E3 → M := fun x => T j (invFun U x)
  have haU (x) : a (U x) = T j x := (hUT _ _).1 (invFun_eq ⟨x, rfl⟩)
  obtain ⟨f, hf, hfa, hfo⟩ := exists_isotopic_transplant (a := a) hUo
    (by
      rintro - ⟨x, rfl⟩ - ⟨y, rfl⟩ e
      rw [haU, haU] at e
      exact (hUT x y).2 e)
    (by
      rintro - ⟨x, rfl⟩
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (unknotTube.isLocalDiffeomorphAt_self 0 x) (T.isLocalDiffeomorphAt_self j x)
        (.of_forall haU)) hK hKU hΦ hΦ0 hΦK
  refine ⟨f, hf, fun x => ?_, fun y hy => hfo y fun ⟨x, hx, hxy⟩ => hy ⟨_, hxy⟩⟩
  rw [← haU, hfa _ ⟨x, rfl⟩, hΦ1, hΨU, haU]

end FurtherProofs.ContactClass

end

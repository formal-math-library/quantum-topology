/-
Every torsion-free lattice of the upper half-space has a system of cusps.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspChart
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Margulis

/-!
# Lattices have systems of cusps

By the lemma of Margulis the elements that move a point little have common fixed boundary points.
Up to translation these are the fixed sets of finitely many elements; the parabolic ones among
them give the cusps, and the short points about the others lie in tubes near the orbit.

## Main results

* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_short_fixedBoundary_eq`: the short
  elements at a point have the same fixed boundary points.
* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_cuspSystem`: the system of cusps.
-/

open OnePoint Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- The elements of a lattice that move a point by at most some `ε > 0` have the same fixed
boundary points. -/
theorem IsTorsionFreeLattice.exists_short_fixedBoundary_eq (hΓ : IsTorsionFreeLattice Γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → dist (g x) x ≤ ε →
      dist (h x) x ≤ ε → fixedBoundary g = fixedBoundary h := by
  obtain ⟨ε, hε, hM⟩ := exists_margulis n
  refine ⟨ε, hε, fun x g hg h hh hg1 hh1 hgd hhd => ?_⟩
  obtain ⟨N, hN, hfi, hnil⟩ := hM Γ hΓ.finite_le x
  exact fixedBoundary_eq_of_isNilpotent hΓ.free hΓ.finite_le
    ((Subgroup.closure_le _).2 fun _ hk => hk.1) hN hfi hnil
    (Subgroup.subset_closure ⟨hg, hgd⟩) (Subgroup.subset_closure ⟨hh, hhd⟩) hg1 hh1

/-- Every torsion-free lattice of the upper half-space has a system of cusps. -/
theorem IsTorsionFreeLattice.exists_cuspSystem (hn : n ≠ 0) (hΓ : IsTorsionFreeLattice Γ)
    (p0 : HalfSpaceModel n) :
    ∃ (k : ℕ) (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (R : ℝ),
      IsCuspSystem Γ a p0 R := by
  classical
  obtain ⟨ε, hε, hshort⟩ := hΓ.exists_short_fixedBoundary_eq
  have hshare : ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → ∀ ξ, ξ ∈ fixedBoundary g →
      ξ ∈ fixedBoundary h → fixedBoundary g = fixedBoundary h := fun g hg h hh hg1 hh1 ξ h1 h2 =>
    fixedBoundary_eq_of_mem hΓ.free hΓ.finite_le hg hh hg1 hh1 h1 h2
  have hne : ∀ g ∈ Γ, g ≠ 1 → (fixedBoundary g).Nonempty := fun g hg hg1 =>
    fixedBoundary_nonempty hΓ.free hΓ.finite_le hg hg1
  obtain ⟨F, hF, hFΓ, hcov⟩ := hΓ.exists_finite_fixedBoundary hn hε hshort hne
  -- the orbits of the parabolic fixed points of the finitely many elements
  let orbit : OnePoint (EuclideanSpace ℝ (Fin n)) → Set (OnePoint (EuclideanSpace ℝ (Fin n))) :=
    fun ξ => {η | ∃ k ∈ Γ, boundaryMap k ξ = η}
  have horbit : ∀ {ξ η}, η ∈ orbit ξ → orbit η = orbit ξ := by
    rintro ξ η ⟨k, hk, rfl⟩
    ext ζ
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l * k, Γ.mul_mem hl hk, boundaryMap_mul _ _ _⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l * k⁻¹, Γ.mul_mem hl (Γ.inv_mem hk), by rw [boundaryMap_mul, boundaryMap_inv_apply]⟩
  let Fp := {f | f ∈ F ∧ (fixedBoundary f).Subsingleton}
  have hpt : ∀ f : Fp, ∃ ξ, ξ ∈ fixedBoundary (f : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
    fun f => hne _ (hFΓ f.2.1).1 (hFΓ f.2.1).2
  choose pt hptf using hpt
  have : Finite Fp := (hF.subset fun f hf => hf.1).to_subtype
  let T : Set (Set (OnePoint (EuclideanSpace ℝ (Fin n)))) := Set.range fun f : Fp => orbit (pt f)
  obtain ⟨k, ⟨e⟩⟩ := (Set.finite_range fun f : Fp => orbit (pt f)).to_subtype.exists_equiv_fin T
  choose q hq using fun i : Fin k => (e.symm i).2
  choose a ha hthin using fun i : Fin k => hΓ.exists_cusp_chart hε hshort hshare
    (hFΓ (q i).2.1).1 (hFΓ (q i).2.1).2 (q i).2.2 (hptf (q i))
  have hτ : ∀ i, (q i : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ∈ cuspStab Γ (a i) := fun i =>
    ⟨(hFΓ (q i).2.1).1, (ha i).symm ▸ hptf (q i)⟩
  choose Bc hBc0 hco hnear using fun i : Fin k =>
    hΓ.exists_cusp_bound hε hshort hshare (hτ i) (hFΓ (q i).2.1).2 (q i).2.2
  -- a parabolic fixed set among the finitely many belongs to a cusp
  have hfind : ∀ f ∈ F, (fixedBoundary f).Subsingleton →
      ∃ i, ∃ h ∈ Γ, boundaryMap h (cuspPoint (a i)) ∈ fixedBoundary f := by
    intro f hf hfs
    refine ⟨e ⟨orbit (pt ⟨f, hf, hfs⟩), ⟨_, rfl⟩⟩, ?_⟩
    have h : orbit (pt (q (e ⟨orbit (pt ⟨f, hf, hfs⟩), ⟨_, rfl⟩⟩))) = orbit (pt ⟨f, hf, hfs⟩) :=
      (hq _).trans (congrArg Subtype.val (e.symm_apply_apply _))
    obtain ⟨h', hh', he'⟩ : pt ⟨f, hf, hfs⟩ ∈
        orbit (pt (q (e ⟨orbit (pt ⟨f, hf, hfs⟩), ⟨_, rfl⟩⟩))) :=
      h.symm ▸ ⟨1, Γ.one_mem, boundaryMap_one _⟩
    exact ⟨h', hh', by rw [ha, he']; exact hptf ⟨f, hf, hfs⟩⟩
  -- the bounds
  obtain ⟨R₀, hR₀0, hR₀⟩ := hΓ.exists_radius p0 hε
  have htube : ∀ f ∈ F, ¬(fixedBoundary f).Subsingleton → ∃ B : ℝ, ∀ x, ∀ h ∈ Γ, h ≠ 1 →
      fixedBoundary h = fixedBoundary f → dist (h x) x ≤ ε → ∃ g ∈ Γ, dist x (g p0) ≤ B :=
    fun f hf hfs => hΓ.exists_tube_bound hε hshare (hFΓ hf).1 (hFΓ hf).2 hfs p0
  choose! Bt hBt using htube
  obtain ⟨R₁, hR₁⟩ := (hF.image Bt).bddAbove
  obtain ⟨R₂, hR₂⟩ := (Set.finite_range fun i =>
    Bc i + dist ((a i).symm (mk' 0 1 one_pos)) p0).bddAbove
  set R := max R₀ (max R₁ R₂)
  have hR₂' : ∀ i, Bc i + dist ((a i).symm (mk' 0 1 one_pos)) p0 ≤ R := fun i =>
    (hR₂ ⟨i, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨k, a, R, fun x => ?_, fun i g hg x => ?_, fun i j g hg x hx hgx => ?_, fun i v => ?_,
    fun g hg hg1 hgs => ?_⟩
  · -- cover
    by_cases hthick : ∀ g ∈ Γ, g ≠ 1 → ε ≤ dist (g x) x
    · obtain ⟨g, hg, hgx⟩ := hR₀ x hthick
      exact .inl ⟨g, hg, hgx.trans (le_max_left _ _)⟩
    push Not at hthick
    obtain ⟨g, hg, hg1, hgx⟩ := hthick
    obtain ⟨l, hl, f, hf, hgf⟩ := hcov g hg hg1 x hgx
    set y := l⁻¹ x with hy
    have hly : l y = x := l.apply_symm_apply x
    set h := l⁻¹ * g * l
    have hh : h ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hl) hg) hl
    have hh1 : h ≠ 1 := fun he => hg1 (by
      rw [show g = l * h * l⁻¹ by simp only [h]; group, he, mul_one, mul_inv_cancel])
    have hhd : dist (h y) y < ε := by
      rwa [← l.dist_eq, hly, show l (h y) = g (l y) from l.apply_symm_apply _, hly]
    have hhf : fixedBoundary h = fixedBoundary f := by
      rw [show h = l⁻¹ * g * l⁻¹⁻¹ by rw [inv_inv], fixedBoundary_conj_eq_image, hgf,
        ← fixedBoundary_conj_eq_image]
      congr 1
      group
    by_cases hfs : (fixedBoundary f).Subsingleton
    · obtain ⟨i, u, hu, hui⟩ := hfind f hf hfs
      set z := u⁻¹ y
      have huz : u z = y := u.apply_symm_apply y
      set h' := u⁻¹ * h * u
      have hh' : h' ∈ cuspStab Γ (a i) := by
        refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hu) hh) hu, ?_⟩
        rw [show h' = u⁻¹ * h * u⁻¹⁻¹ by rw [inv_inv], fixedBoundary_conj_eq_image, hhf]
        exact ⟨_, hui, boundaryMap_inv_apply u _⟩
      have hh'1 : h' ≠ 1 := fun he => hh1 (by
        rw [show h = u * h' * u⁻¹ by simp only [h']; group, he, mul_one, mul_inv_cancel])
      have hh'd : dist (h' z) z ≤ ε := by
        rw [← u.dist_eq, huz, show u (h' z) = h (u z) from u.apply_symm_apply _, huz]
        exact hhd.le
      by_cases hhi : 1 ≤ (a i z).height
      · exact .inr ⟨i, u⁻¹ * l⁻¹, Γ.mul_mem (Γ.inv_mem hu) (Γ.inv_mem hl), hhi⟩
      obtain ⟨w, hw, hwd⟩ := hnear i z h' hh' hh'1 hh'd (not_le.1 hhi)
      refine .inl ⟨l * u * w, Γ.mul_mem (Γ.mul_mem hl hu) hw.1, ?_⟩
      rw [← hly, ← huz]
      change dist (l (u z)) (l (u (w p0))) ≤ R
      rw [IsometryEquiv.dist_eq, IsometryEquiv.dist_eq]
      refine (dist_triangle _ (w ((a i).symm (mk' 0 1 one_pos))) _).trans ?_
      rw [IsometryEquiv.dist_eq w]
      exact (add_le_add hwd le_rfl).trans (hR₂' i)
    · obtain ⟨w, hw, hwd⟩ := hBt f hf hfs y h hh hh1 hhf hhd.le
      refine .inl ⟨l * w, Γ.mul_mem hl hw, ?_⟩
      rw [← hly]
      change dist (l y) (l (w p0)) ≤ R
      rw [IsometryEquiv.dist_eq]
      exact hwd.trans ((hR₁ (Set.mem_image_of_mem _ hf)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  · -- heights
    obtain ⟨L, b, hL⟩ :=
      height_apply_of_mem_cuspStab hshare (hτ i) (hFΓ (q i).2.1).2 (q i).2.2 hg
    rw [hL, height_similarity, one_mul]
  · -- separation
    obtain ⟨h, hh, hh1, hhd⟩ := hthin i x hx
    obtain ⟨h', hh', hh'1, hh'd⟩ := hthin j (g x) hgx
    set h'' := g⁻¹ * h' * g
    have hh''d : dist (h'' x) x ≤ ε := by
      rw [← g.dist_eq, show g (h'' x) = h' (g x) from g.apply_symm_apply _]
      exact hh'd.le
    have hh''1 : h'' ≠ 1 := fun he => hh'1 (by
      rw [show h' = g * h'' * g⁻¹ by simp only [h'']; group, he, mul_one, mul_inv_cancel])
    have heq : fixedBoundary h = fixedBoundary h'' := hshort x h hh.1 h''
      (Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hh'.1) hg) hh1 hh''1 hhd.le hh''d
    have hmem : boundaryMap g⁻¹ (cuspPoint (a j)) ∈ fixedBoundary h := by
      rw [heq, show h'' = g⁻¹ * h' * g⁻¹⁻¹ by rw [inv_inv], fixedBoundary_conj_eq_image]
      exact ⟨_, hh'.2, rfl⟩
    have hcp : boundaryMap g⁻¹ (cuspPoint (a j)) = cuspPoint (a i) :=
      (subsingleton_of_mem_cuspStab hshare (hτ i) (hFΓ (q i).2.1).2 (q i).2.2 hh hh1).2 hmem hh.2
    have hij : i = j := by
      refine e.symm.injective (Subtype.ext ?_)
      rw [← hq i, ← hq j]
      refine (horbit ⟨g, hg, ?_⟩).symm
      rw [← ha i, ← hcp, boundaryMap_apply_inv, ha j]
    subst hij
    refine ⟨rfl, hg, ?_⟩
    rw [mem_fixedBoundary]
    conv_lhs => rw [← hcp]
    exact boundaryMap_apply_inv g _
  · obtain ⟨g, hg, hgv⟩ := hco i v
    exact ⟨g, hg, hgv.trans ((le_add_of_nonneg_right dist_nonneg).trans (hR₂' i))⟩
  · -- parabolic elements
    obtain ⟨ξ, hξ⟩ := hne g hg hg1
    obtain ⟨b, hb⟩ := exists_boundaryMap_eq_infty ξ
    have hbξ := cuspPoint_eq_of_boundaryMap hb
    obtain ⟨L, c, hL⟩ := exists_eq_similarity_one_of_subsingleton (a := b) (hbξ.symm ▸ hξ) hgs
    obtain ⟨H, hH1, hH⟩ := exists_height_dist_lt (n := n) ‖c‖ hε
    obtain ⟨l, hl, f, hf, hgf⟩ := hcov g hg hg1 (b.symm (mk' 0 H (by linarith))) (by
      rw [← dist_conj_apply b, hL, b.apply_symm_apply]
      exact hH L c 0 H (by linarith) (by simp) le_rfl)
    rw [fixedBoundary_conj_eq_image] at hgf
    have hfs : (fixedBoundary f).Subsingleton := fun x hx y hy =>
      (boundaryMap_bijective l).1 (hgs (hgf ▸ Set.mem_image_of_mem _ hx)
        (hgf ▸ Set.mem_image_of_mem _ hy))
    obtain ⟨i, u, hu, hui⟩ := hfind f hf hfs
    exact ⟨i, l * u, Γ.mul_mem hl hu,
      hgf ▸ ⟨_, hui, (boundaryMap_mul l u _).symm⟩⟩

end Hyperbolic.HalfSpaceModel

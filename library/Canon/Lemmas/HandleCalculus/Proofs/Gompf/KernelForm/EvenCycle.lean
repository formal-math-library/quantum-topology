/-
Arf invariants on a minimal cycle with a system of signs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.EvenKernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Interpolate
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetClasses
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetEnds
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetFamily
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.TurnSystem
import Canon.Lemmas.Tame.Laurent

/-!
# Arf invariants on a minimal cycle with a system of signs

Let `h` be a homeomorphism of closed four-manifolds whose source has no bounding turns, and let a
cocycle modulo two near a cycle of triangles of the target, but off the triangles, count the turns
about them.  A map which is close to `h` and standard over the two-skeleton has an Arf invariant
over each triangle.  We show that their sum over the cycle is zero: the map is changed to `h` away
from the triangles, and the form of the kernel over the complement of the triangles, with the signs
given by the cocycle, is unimodular once two is inverted.

## Main results

* `HandleCalculus.Gompf.sum_tubeParity_mul_eq_zero`: the parities of the curves of some sheets.
* `HandleCalculus.Gompf.exists_dotProduct_eq_zero_of_signs`: the Arf invariants.
-/

open Set Function Filter Topology Finsupp Canon Canon.EdgeTwist
open HandleCalculus.Wall
open scoped Manifold ContDiff unitInterval Matrix

noncomputable section

namespace HandleCalculus.Gompf

section Signs

variable {M : ClosedFour} {Y : Type} [TopologicalSpace Y] {f : C(M.carrier, Y)} {W : Set Y}
  {hW : IsOpen W} {S R κ : Type} [CommRing S] [CommRing R] {θ : EdgeTwist W S} {ψ : S →+* R}
  {ε : S →+* ZMod 2} {e : κ → HandleModel → M.carrier} {r : ℝ}

/-- The intersection numbers of the classes of the curves, for a system that is its own inverse. -/
theorem CurveClasses.of_inv (A : CurveClasses f hW θ ψ ε e r) (hθ : θ = θ.inv)
    (hθf : θ.comap (f.restrictPreimage W) = (θ.comap (f.restrictPreimage W)).inv) {c c' : κ ⊕ κ}
    {P : S → Prop} (h : ∀ x, IsDouble (θ.inv.comap (f.restrictPreimage W)) (A.turn c') A.factor
      (A.chain c') x → P (twistedForm (hW.preimage f.continuous) rfl (A.cls c).1 x)) :
    P (twistedForm (hW.preimage f.continuous) hθf (A.cls c).1 (A.cls c').1) := by
  have key : ∀ (η : EdgeTwist W S) (_ : η = θ.inv) (h' : η.comap (f.restrictPreimage W) =
      (θ.comap (f.restrictPreimage W)).inv) x,
      IsDouble (η.comap (f.restrictPreimage W)) (A.turn c') A.factor (A.chain c') x →
        P (twistedForm (hW.preimage f.continuous) h' (A.cls c).1 x) := by
    rintro _ rfl _ x hx
    exact h x hx
  exact key θ hθ hθf _ (A.isDouble c')

end Signs

variable {M N : ClosedFour} {ι : Type} [Finite ι] {f : C(M.carrier, N.carrier)}
  {h : M.carrier ≃ₜ N.carrier} {W : Set N.carrier} {g : ι → ℕ}
  {φ : ι → CellModel 2 2 → N.carrier} {e : (Σ s, Fin (g s)) → HandleModel → M.carrier}

/-- **The parities of the curves of some sheets.**  If there is a system of signs off the sheets
with the sign `-1` on the small circles about them, then the sum of the products of the parities
over all handles is zero. -/
theorem sum_tubeParity_mul_eq_zero [ConnectedSpace M.carrier]
    (hM : ∀ z : M.carrier, ¬TurnBounds univ z) (hh : f.Homotopic (h : C(M.carrier, N.carrier)))
    (hs : ∀ s, IsHandleSheet f W (φ s) fun i => e ⟨s, i⟩)
    (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t)))
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') (hW : IsOpen W)
    {θ : EdgeTwist W ℤ} (hθi : θ = θ.inv) (hθ : ∀ s, ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : N.carrier) = complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) →
        θ.val γ = -1) [Fintype (Σ s, Fin (g s))] :
    ∑ i, tubeParity (firstTube (e i)) * tubeParity (secondTube (e i)) = 0 := by
  classical
  let ψ := Int.castRingHom (ZMod 2)
  have hψ : Surjective ψ := ZMod.intCast_surjective
  have hb (k : ℕ) : Bijective (pushHomology (EdgeTwist.trivial (univ : Set N.carrier) (ZMod 2))
      (f.restrictPreimage univ) k) :=
    hh.symm.elim fun K => bijective_pushHomology_restrictPreimage h K (by simp) _ k
  obtain ⟨r, ⟨A⟩⟩ := (eventually_nonempty_curveClasses hM hh hs hd (Q := univ)
    (fun _ _ => trivial) hf hW isOpen_univ (subset_univ W) (θ := θ) (ψ := ψ)
    (η := EdgeTwist.trivial _ _) (EdgeTwist.eq_trivial _) hb hψ (ZMod.ker_intCastRingHom 2)
    two_ne_zero hθ ψ).exists
  have hθf : θ.comap (f.restrictPreimage W) = (θ.comap (f.restrictPreimage W)).inv :=
    congrArg (fun η => η.comap (f.restrictPreimage W)) hθi
  -- the intersection numbers
  let F (c c' : (Σ s, Fin (g s)) ⊕ (Σ s, Fin (g s))) : ℤ :=
    twistedForm (hW.preimage f.continuous) hθf (A.cls c).1 (A.cls c').1
  have hF c c' : F c c' = F c' c := twistedForm_symm _ hθf hθf _ _
  have h1 c : ∃ n, F c c = 4 * n ∧ ψ n = tubeParity (curveTube e c) :=
    A.of_inv hθi hθf (P := fun a => ∃ n, a = 4 * n ∧ ψ n = tubeParity (curveTube e c)) fun x hx =>
      A.exists_self_eq c _ _ x A.map_factor hx rfl
  have h2 c c' (hc : c.elim id id ≠ c'.elim id id) : ∃ n, F c c' = 4 * n :=
    A.of_inv hθi hθf (P := fun a => ∃ n, a = 4 * n) fun x hx =>
      A.exists_eq_four_mul c c' _ _ x hc hx
  have h3 i : ∃ n, F (.inl i) (.inr i) = 2 * n ∧ ψ n ≠ 0 :=
    A.of_inv hθi hθf (P := fun a => ∃ n, a = 2 * n ∧ ψ n ≠ 0) fun x hx =>
      (A.exists_eq_two_mul i _ _ x A.map_factor hx).imp fun n hn => ⟨hn.1, hn.2.ne_zero⟩
  choose d hd₁ hd₂ using h1
  have h4 c c' : ∃ n, F c c' = 2 * n := by
    by_cases hc : c.elim id id = c'.elim id id
    · rcases c with i | i <;> rcases c' with j | j <;> obtain rfl : i = j := hc
      exacts [⟨2 * d _, (hd₁ _).trans (by ring)⟩, (h3 i).imp fun _ h => h.1,
        hF _ _ ▸ (h3 i).imp fun _ h => h.1, ⟨2 * d _, (hd₁ _).trans (by ring)⟩]
    · exact (h2 c c' hc).elim fun n hn => ⟨2 * n, hn.trans (by ring)⟩
  choose B hB using h4
  have hdiag c : B c c = 2 * d c := by linarith [hB c c, hd₁ c]
  have hne c c' (hc : c.elim id id ≠ c'.elim id id) : Even (B c c') :=
    (h2 c c' hc).elim fun n hn => ⟨n, by linarith [hB c c']⟩
  -- the kernel over the integers with a half
  let R := Localization.Away (2 : ℤ)
  have : IsDomain R := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  have : IsPrincipalIdealRing R :=
    Skein.isPrincipalIdealRing_of_isLocalization (Submonoid.powers (2 : ℤ)) R
  have h2R : IsUnit (2 : R) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := R) (2 : ℤ)
    rwa [map_ofNat] at this
  have hu s (γ : SingularSimplex W 1)
      (hγ : ∀ t, (γ t : N.carrier) = complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) :
      IsUnit ((θ.mapRing (algebraMap ℤ R)).val γ - 1 : R) := by
    rw [show (θ.mapRing (algebraMap ℤ R)).val γ = Units.map (algebraMap ℤ R) (θ.val γ) from rfl,
      hθ s γ hγ]
    convert h2R.neg using 1
    norm_num
  have hdiag' c : Even (B c c) := (hdiag c).symm ▸ even_two_mul _
  have hψ2 (n : ℤ) : ψ n = 0 ↔ Even n := by
    rw [even_iff_two_dvd]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd n 2
  have key : Even (∑ i, d (.inl i) * d (.inr i)) := even_sum_mul_of_kernel hh hW hθi
    (finite_ker_pushHomology_of_isHandleSheet hW hs hf θ 2) (R := R) rfl
    (finite_ker_pushHomology_of_isHandleSheet hW hs hf _ 2)
    (fun φ hφ => exists_sub_coboundary_mem_of_isHandleSheet hW hs hf hu hφ)
    A.top_le_span (A := .of B) (fun _ => hdiag _) (fun _ => hdiag _)
    (fun i j => (eq_or_ne i j).elim (fun h => h ▸ hdiag' _) (hne (.inl i) (.inl j)))
    (fun i j => (eq_or_ne i j).elim (fun h => h ▸ hdiag' _) (hne (.inr i) (.inr j)))
    (fun i j => ⟨fun ho => by_contra fun h =>
      Int.not_even_iff_odd.2 ho (hne (.inl i) (.inr j) h), ?_⟩) hθf hB
  · have h1 := (hψ2 _).2 key
    rw [map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [map_mul, hd₂, hd₂]
    rfl
  · rintro rfl
    obtain ⟨n, hn, h0⟩ := h3 i
    obtain rfl : B (.inl i) (.inr i) = n := by linarith [hB (.inl i) (.inr i)]
    exact Int.not_even_iff_odd.1 ((hψ2 _).not.1 h0)

/-- **Arf invariants on a minimal cycle** with a system of signs.  Near a homeomorphism, the Arf
invariants of a standard map over the triangles of the cycle have the sum zero. -/
theorem exists_dotProduct_eq_zero_of_signs {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) (h : M.carrier ≃ₜ N.carrier)
    (hM : IsAdmissible ⟨M, ⟨h, h.continuous⟩⟩) {z : T.Simplex 2 → ZMod 2} {V : Set N.carrier}
    {u v : C(V, Circle)} {c : SingularSimplex N.carrier 1 → ZMod 2}
    (hc : IsTurnCochain (cycleBody z) u v 0 c) : ∃ O : Set (M.carrier × N.carrier), IsOpen O ∧
      (∀ x, (x, h x) ∈ O) ∧ ∀ G : C(M.carrier, N.carrier), (∀ x, (x, G x) ∈ O) →
        IsStandardOver G (skeleton T 2) → ∀ o : T.Simplex 2 → ZMod 2,
          (∀ s, HasArf G (T.simplex s.1) (o s)) → z ⬝ᵥ o = 0 := by
  have := hM.connectedSpace
  obtain ⟨O, hO, hhO, hGO⟩ := exists_interpolate (h : C(M.carrier, N.carrier))
    (isClosed_cycleBody z).isCompact hc.isOpen hc.subset
  refine ⟨O, hO, hhO, fun G hG hGs o ho => ?_⟩
  obtain ⟨-, f, U, U', hf, hU, hzU, hfU, hfG, hU', hVU', hfU', hfh⟩ := hGO G hG
  obtain ⟨g, φ, e, hs, hφV, hd, hoe, hq⟩ :=
    exists_sheetFamily hT hc.isOpen hc.subset hGs ho hU hzU hfU hfG hU' hVU' hfU' hfh
  have key := sum_tubeParity_mul_eq_zero (e := fun i => e i.1 i.2) hM.not_turnBounds hf hs hd hq
    (hc.isOpen.sdiff (isClosed_cycleBody z)) (hc.signTwist_inv ℤ).symm fun s γ hγ => ?_
  · rw [Fintype.sum_sigma] at key
    have h1 : ∀ s, z s * o s = if z s ≠ 0 then o s else 0 := fun s => by
      split_ifs with h
      · rw [eq_one_of_ne_zero h, one_mul]
      · rw [not_not.1 h, zero_mul]
    rw [dotProduct, Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_filter,
      Finset.sum_subtype _ (p := fun s => z s ≠ 0) (by simp)]
    exact (Finset.sum_congr rfl fun s _ => hoe s).trans key
  · have hV p : complexTube (φ s) p ∈ V := hφV s (mem_range_self _)
    refine hc.signTwist_val ℤ (hs s).isOpenEmbedding_complexTube (range_subset_iff.2 hV)
      (fun p => ?_) (p := (0, 1)) fun t => (hγ t).trans (by rw [one_mul])
    exact not_iff_not.1 ((and_iff_right (hV p)).symm.trans ((hs s).complexTube_mem_iff p))

end HandleCalculus.Gompf

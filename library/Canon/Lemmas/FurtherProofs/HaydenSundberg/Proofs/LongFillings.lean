import Canon.Bridge.Proofs.Hyperbolic.EndSlope
import Canon.Lemmas.Hyperbolic.CurveLift
import Canon.Lemmas.Manifold3.PantsFilling
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FillingExclusion
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FillingSymmetries

/-!
# Long fillings of the rings have no symmetries

Let the interior of a compact orientable manifold with five boundary tori have a hyperbolic
structure of finite volume, whose group has the pattern of a knot with four rings about it. Fill the
tori of the rings along slopes `(1, t n i)` that grow at different rates, except that the slopes of
the rings `1` and `2` have a constant sum. Then every isometry that normalises the group of a
structure on a long filling lies in this group.

## Main results

* `FurtherProofs.HaydenSundberg.exists_slopes`: slopes with these rates of growth.
* `FurtherProofs.HaydenSundberg.Pattern.eventually_mem_of_isDehnFilling`: the isometries that
  normalise the group of a long filling lie in the group.
-/

noncomputable section

open Filter Hyperbolic Set
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- There are integers `t n i` that grow at different rates for the four values of `i`, except that
`t n 0` and `t n 1` have the sum `g`. -/
theorem exists_slopes (g : ℤ) : ∃ t : ℕ → Fin 4 → ℤ,
    (∀ i, Tendsto (fun n => |t n i|) atTop atTop) ∧ (∀ n, t n 0 + t n 1 = g) ∧
      ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
        Tendsto (fun n => |(|t n i| - |t n j|)|) atTop atTop := by
  have key : ∀ f : ℕ → ℤ, (∀ n, n - |g| ≤ f n) → Tendsto f atTop atTop := fun f hf =>
    tendsto_atTop_mono hf (tendsto_atTop_add_const_right _ (-|g|) tendsto_natCast_atTop_atTop)
  refine ⟨fun n => ![g + n, -n, 2 * n, 3 * n], fun i => key _ fun n => ?_, fun n => ?_,
    fun i j hij h => key _ fun n => ?_⟩
  · fin_cases i <;> simp <;> grind
  · simp
  · fin_cases i <;> fin_cases j <;> simp at hij h ⊢ <;> grind

namespace Pattern

/-- **Long fillings of the rings have no symmetries.**  Let the group of a hyperbolic structure of
finite volume on the interior of `M` have the pattern of a knot with four rings, and fill the tori
of the rings along slopes `(1, t n i)` that grow at different rates, except that the slopes of the
first two rings have a constant sum. For all large `n`, an isometry that normalises the group of a
structure on the interior of the filling lies in the group. -/
theorem eventually_mem_of_isDehnFilling {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (T : Manifold3.BoundaryTori M 5)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) {S : CompleteStructure ((𝓡∂ 3).interior M)}
    (hvol : S.volume < ⊤) (P : Pattern S.Γ)
    (hm : ∀ i, S.Represents Subtype.val (T.curve i 1 0) (P.m i))
    (hl : ∀ i, S.Represents Subtype.val (T.curve i 0 1) (P.l i))
    {t : ℕ → Fin 4 → ℤ} {g : ℤ} (ht : ∀ i, Tendsto (fun n => |t n i|) atTop atTop)
    (hg : ∀ n, t n 0 + t n 1 = g)
    (hne : ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
      Tendsto (fun n => |(|t n i| - |t n j|)|) atTop atTop)
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (hX : ∀ n, Manifold3.IsDehnFilling M (fun i : Fin 4 => range (T.torus i.succ))
      (fun i => T.curve i.succ 1 (t n i)) (X n))
    (Y : ℕ → Type*) [∀ n, TopologicalSpace (Y n)]
    (φ : ∀ n, Y n ≃ₜ ↥(TopManifold.boundary 3 (X n))ᶜ) (S' : ∀ n, CompleteStructure (Y n))
    (π : ∀ n, S.Γ →* (S' n).Γ) (hπ : ∀ n, Function.Surjective (π n))
    (hπt : ∀ n i γ, S.Represents Subtype.val (T.curve i.succ 1 (t n i)) γ → π n γ = 1) :
    ∀ᶠ n in atTop, ∀ f : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (S' n).Γ.map (MulAut.conj f).toMonoidHom = (S' n).Γ → f ∈ (S' n).Γ := by
  obtain ⟨hΓ, -⟩ := S.exists_cuspBasis_interior hor hvol
  have hΓ' : Function.Surjective (moebius.subgroupComap S.Γ) := fun γ => by
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
    exact ⟨⟨A, show moebius A ∈ S.Γ by rw [hA]; exact γ.2⟩, Subtype.ext hA⟩
  obtain ⟨b, hslope, hb⟩ := exists_symmetry_of_fillings T hor S hvol
  have hconj : ∀ {c : Circle → M} {γ γ' : S.Γ}, S.Represents Subtype.val c γ →
      S.Represents Subtype.val c γ' → IsConj γ γ' := fun h h' => by
    obtain ⟨δ, hδ, h⟩ := h.exists_mul_eq_mul Topology.IsEmbedding.subtypeVal Subtype.range_coe h'
    refine (isConj_iff.2 ⟨⟨δ, hδ⟩, Subtype.ext ?_⟩ : IsConj _ _).symm
    exact mul_inv_eq_iff_eq_mul.2 h.symm
  let Q := P.ofIsConj (m := b.meridian) (l := b.longitude)
    (fun i => hconj (hm i) (by simpa using (hslope i 1 0).represents))
    (fun i => hconj (hl i) (by simpa using (hslope i 0 1).represents))
  let J : Set (Fin 5) := {i | i ≠ 0}
  let u : ℕ → Fin 5 → ℤ := fun n => Fin.cons 0 (t n)
  by_contra hcon
  have hP := not_eventually.1 hcon
  simp only [not_forall, exists_prop] at hP
  choose! f hf using fun n (h : ∃ f : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    (S' n).Γ.map (MulAut.conj f).toMonoidHom = (S' n).Γ ∧ f ∉ (S' n).Γ) => h
  have hu : ∀ i ∈ J, Tendsto (fun n => |u n i|) atTop atTop := fun i hi => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact ht i
  have hE : ∀ E : Finset (ℤ × ℤ), ∀ᶠ n in atTop, ∀ i ∈ J, ((1, u n i) : ℤ × ℤ) ∉ E := fun E => by
    obtain ⟨B, hB⟩ := (E.image fun d => |d.2|).bddAbove
    simp only [eventually_all]
    exact fun i hi => ((hu i hi).eventually_gt_atTop B).mono fun n hn hmem =>
      hn.not_ge (hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hmem)))
  have hX' : ∀ n, Manifold3.IsDehnFilling M (fun i : J => range (T.torus i))
      (fun i : J => T.curve i 1 (u n i)) (X n) := fun n => by
    let e : J ≃ Fin 4 := (finSuccAboveEquiv 0).symm
    have he : ∀ k : J, (e k).succ = k := fun k =>
      congrArg Subtype.val ((finSuccAboveEquiv 0).apply_symm_apply k)
    obtain ⟨h1, h2, j, G, hG⟩ := hX n
    rw [show (fun i : J => range (T.torus i)) = fun k => range (T.torus (e k).succ) from
        funext fun k => by rw [he],
      show (fun i : J => T.curve i 1 (u n i)) = fun k => T.curve (e k).succ 1 (t n (e k)) from
        funext fun k => by rw [← he k]; rfl]
    exact ⟨h1, fun k => h2 (e k), j, _, hG.comp_equiv e⟩
  have hπ' : ∀ n, ∀ i ∈ J, π n (b.meridian i ^ (1 : ℤ) * b.longitude i ^ u n i) = 1 :=
    fun n i hi => by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact hπt n i _ (hslope _ 1 _).represents
  obtain ⟨c, ψ, hc, hψ, hfreq⟩ := hb (fun _ => J) (fun n i => (1, u n i))
    (fun n i _ => isCoprime_one_left) hE X hX' Y φ S' π hπ hπ' f _ hP hf
  refine hc (mem_of_isFillingMap (P := Q) b.isCuspBasis hΓ' (t := u) (g := g) (ρ := π) hu hg
    (fun i j hi hj hij h => ?_) hψ (hfreq.mono fun n hn => ⟨hn.2.1, fun x => ?_⟩))
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact hne i j (fun h => hij (congrArg _ h)) fun h' => h (h'.imp
      (And.imp (congrArg Fin.succ) (congrArg Fin.succ))
      (And.imp (congrArg Fin.succ) (congrArg Fin.succ)))
  · obtain ⟨δ, hδ⟩ := hn.2.2
    rw [← Subtype.val_inj, ← hδ, Subgroup.coe_one, conj_eq_one_iff, OneMemClass.coe_eq_one]

end Pattern

end FurtherProofs.HaydenSundberg

end

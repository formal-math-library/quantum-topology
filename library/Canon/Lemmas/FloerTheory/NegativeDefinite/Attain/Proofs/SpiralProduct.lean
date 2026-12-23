/-
The odd count of a product of factors whose sides are matched by permutations.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FactorTriangle
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# Products with permuted sides

At a generator the factor `k` may have its sides on the circles `πa k`, `πb k`, `πc k` of the
three families.  The product is then still a triangle of index zero, alone in the classes that
vanish where its own does, and these classes have eventually oddly many triangles.

## Main results

* `FloerTheory.NegativeDefinite.exists_permuted_oddCount`: the class and the count.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3 FloerAnalysis
  SymmetricProductSpace

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Ψ : Fin M.d → ℂ → M.Surface}
  (πa πb πc : Equiv.Perm (Fin M.d))

/-- **The class of a product with permuted sides, and its count.**  Its index is zero, it vanishes
outside the factors and at its vertices the classes that vanish where it does have eventually
oddly many triangles. -/
theorem exists_permuted_oddCount
    (hF : ∀ k, IsTriangleFactor (circleSet (M.curve i)) (circleSet (M.curve j))
      (circleSet (M.curve l)) (Ψ k))
    (hT : ∀ k, HasFactorTurns (M.curve i (πa k)) (M.curve j (πb k)) (M.curve l (πc k)) (Ψ k))
    (hdisj : Pairwise (onFun Disjoint fun k => Ψ k '' closedBall 0 1))
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hw : ∀ m k, M.w m ∉ Ψ k '' closedBall 0 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : M.IsAdmissible) :
    ∃ (ψ : M.TriClass x y v)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)),
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ ∧
      IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ 0 ∧
      (∀ p, (∀ k, p ∉ Ψ k '' closedBall 0 1) → IsTriangleMultiplicity p ψ 0) ∧
      ∀ Δ : MultiAnalyticData M, Surgery.HasOddCountAt Δ i j l x.1 y.1 v.1
        {p | (∀ m, p ∉ circleSet (M.curve m)) ∧ IsTriangleMultiplicity p ψ 0} := by
  obtain ⟨u, hu, hhol⟩ := exists_productDisc (fun k => (hF k).continuousOn)
    fun k => (hF k).mdifferentiableAt
  have hside : ∀ {c : Fin N} (π' : Equiv.Perm (Fin M.d)) (z : ℂ),
      (∀ k, Ψ k z ∈ range (M.curve c (π' k))) →
      SymmetricProductSpace.mk (fun k => Ψ k z) ∈ torus (range ∘ M.curve c) := fun {c} π' z h =>
    ⟨fun k => Ψ (π'.symm k) z,
      fun k => by simpa only [comp_apply, π'.apply_symm_apply] using h (π'.symm k),
      (mk_eq_mk_iff _ _).2 ⟨π', funext fun k => by simp⟩⟩
  have hW : IsWhitneyTriangle (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x.1 y.1 v.1 u := by
    refine ⟨fun z hz => by rw [hu, hz, hx], fun z hz => by rw [hu, hz, hy],
      fun z hz => by rw [hu, hz, hv], fun z h1 h2 => ?_, fun z h1 h2 h3 => ?_,
      fun z h1 h2 h3 => ?_⟩ <;> rw [hu]
    exacts [hside πa z fun k => ((hT k).mem h1).1 h2,
      hside πb z fun k => ((hT k).mem h1).2.1 h2 h3,
      hside πc z fun k => ((hT k).mem h1).2.2 h2 h3]
  have hzero : ∀ p, (∀ k, p ∉ Ψ k '' closedBall 0 1) →
      IsTriangleMultiplicity p (Quot.mk _ ⟨u, hW⟩ : M.TriClass x y v) 0 := fun p hp => by
    refine ⟨u, hW, rfl, ∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty z),
      by simp, by simp⟩
    rintro ⟨r, hr, hmem⟩
    have he : diskExtension u z = SymmetricProductSpace.mk fun k => Ψ k z :=
      (dif_pos hz).trans (hu ⟨z, hz⟩)
    have hpt : p ∈ points (SymmetricProductSpace.mk fun k => Ψ k z) := by
      rw [← he, ← hr]
      exact mem_points_mk.2 hmem
    obtain ⟨k, hk⟩ := mem_points_mk.1 hpt
    exact hp k ⟨z, hz, hk⟩
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb hmx hmy hmv
    using hT
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ k, (h k ∘ w k) '' closedBall 0 1 ⊆ Ψ k '' closedBall 0 1 := fun k =>
    image_subset_iff.2 fun z hz => ⟨z, hz, (hhw k z hz).symm⟩
  have hdisj' : Pairwise (onFun Disjoint fun k => (h k ∘ w k) '' closedBall 0 1) :=
    fun k k' hkk => (hdisj hkk).mono (himg k) (himg k')
  have huw : ∀ z, u z = SymmetricProductSpace.mk fun k => h k (w k z) := fun z =>
    (hu z).trans (congrArg _ (funext fun k => (hhw k z z.2).symm))
  refine ⟨Quot.mk _ ⟨u, hW⟩, u, hu, ⟨hW, rfl, hhol.1, fun z hz => hhol.2 z hz⟩, ?_, hzero,
    fun Δ J hJ hlim K hfam hK => ?_⟩
  · exact isTriangleIndex_immersedTriangle (α := M.curve i) (β := M.curve j) (γ := M.curve l)
      hχ hwc hwO hdisj' huw hW (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
      (M.isCurveFamily_curve l) πa πb πc (σa := fun s m => σa m s) (σb := fun s m => σb m s)
      (σc := fun s m => σc m s) (La := fun s m => La m s) (Lb := fun s m => Lb m s)
      (Lc := fun s m => Lc m s)
      (fun s hs m => (ha m s hs).1.trans (hhw m _ (hcirc s)).symm)
      (fun s hs m => (hc m s hs).1.trans (hhw m _ (hcirc s)).symm)
      (fun s hs m => (hb m s hs).1.trans (hhw m _ (hcirc s)).symm) hLac hLcc hLbc
      (fun s hs m => (ha m s hs).2) (fun s hs m => (hc m s hs).2) (fun s hs m => (hb m s hs).2)
      hmx hmy hmv fun _ => rfl
  set ψ : M.TriClass x y v := Quot.mk _ ⟨u, hW⟩
  set D₀ : Set M.Surface := {p | (∀ m, p ∉ circleSet (M.curve m)) ∧ IsTriangleMultiplicity p ψ 0}
  have hoff : ∀ p ∈ D₀, ∀ m, p ∉ circleSet (M.curve m) := fun p hp => hp.1
  have hopen : IsOpen (⋃ k, Ψ k '' closedBall 0 1)ᶜ :=
    (isClosed_iUnion_of_finite fun k => (isCompact_factor_image hF k).isClosed).isOpen_compl
  have hdense : (⋃ k, Ψ k '' closedBall 0 1)ᶜ ⊆ closure D₀ := fun q hq =>
    closure_mono (fun p hp => by
      exact ⟨fun m h => hp.2 (mem_iUnion.2 ⟨m, h⟩),
        hzero p fun k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)⟩)
      ((M.dense_compl_curves.open_subset_closure_inter hopen) hq)
  have hw₀ : range M.w ⊆ D₀ := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun c hc => M.w_notMem_familySet m (mem_iUnion.2 ⟨c, hc⟩), hzero _ (hw m)⟩
  have hoff' : ∀ q ∈ D₀, ∀ k, q ∉ range (M.curve i k) ∧ q ∉ range (M.curve j k) ∧
      q ∉ range (M.curve l k) := fun q hq k =>
    ⟨fun h => hq.1 i (mem_iUnion.2 ⟨k, h⟩), fun h => hq.1 j (mem_iUnion.2 ⟨k, h⟩),
      fun h => hq.1 l (mem_iUnion.2 ⟨k, h⟩)⟩
  have huψ : u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ :=
    ⟨hW, rfl, hhol.1, fun z hz => hhol.2 z hz⟩
  have huniq : {w | ∃ c : M.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨ψ, fun q hq => hq.2, huψ⟩, fun w ⟨c, hc, hwc⟩ =>
      eq_factors_of_zero hF hdisj hx hy hv hu hoff hdense hc hwc⟩
  have hm : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ Ψ k '' closedBall 0 1 := fun k z hz =>
    mem_image_of_mem _ hz
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hfred, hindexF⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hij hjl hil 1
  exact Δ.eventually_odd_immersedTriangle hij hjl hil (p := (3 : ℝ≥0∞)) (by norm_num)
    ENNReal.ofNat_ne_top hfred hindexF hW hw₀ hoff' huniq hJ hlim hfam hK hχ hwc hwO hdisj' huw
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hx
      fun k => (hF k).noDisc_x)
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hy
      fun k => (hF k).noDisc_y)
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hv
      fun k => (hF k).noDisc_v)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw₀ x y v) πa πb πc
    (σa := fun s k => σa k s) (σb := fun s k => σb k s) (σc := fun s k => σc k s)
    (La := fun s k => La k s) (Lb := fun s k => Lb k s) (Lc := fun s k => Lc k s)
    (fun s hs k => (ha k s hs).1.trans (hhw k _ (hcirc s)).symm)
    (fun s hs k => (hc k s hs).1.trans (hhw k _ (hcirc s)).symm)
    (fun s hs k => (hb k s hs).1.trans (hhw k _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs k => (ha k s hs).2) (fun s hs k => (hc k s hs).2) (fun s hs k => (hb k s hs).2)
    hmx hmy hmv fun _ => rfl

end FloerTheory.NegativeDefinite

end

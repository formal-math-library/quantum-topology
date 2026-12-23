/-
Lemmas only: several disjoint lattice loops have the class of polygons through two skew lines.
-/
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.PolygonFamily
import Canon.Lemmas.Grid.CubicalKnot.Stretch

/-!
# Disjoint lattice loops drawn on two skew lines

The motions of `Canon.Lemmas.Grid.CubicalKnot.Fold` and `Canon.Lemmas.Grid.CubicalKnot.Stretch`
move drawings of the vertices through embeddings.  Along them several disjoint lattice loops stay
simple and disjoint, so whatever is kept along such motions is kept from the lattice to the
drawing on two skew lines; the class of the loops is such a thing.

## Main results

* `FloerLinks.Detection.LatticeLink.injOn_polygonPoint_of_isEdgeEmbedding`: embedded drawings
  of disjoint loops are disjoint simple polygons.
* `FloerLinks.Detection.LatticeLink.exists_nearIso_latticePoint_iff_joinVertex`: disjoint loops
  have the class of polygons on two skew lines.

The one-loop forms in those two files are the case `l = 1`; their motions are the ones used here.
-/

open Set Complex

open scoped Manifold

namespace FloerLinks.Detection.LatticeLink

open Grid Grid.Cubical

variable {l : ℕ} {m : Fin l → ℕ} {u : (k : Fin l) → Fin (m k + 1) → Vertex}

/-- Disjoint loops of the lattice, drawn by an embedding, are disjoint simple polygons. -/
theorem injOn_polygonPoint_of_isEdgeEmbedding {S : Set Vertex}
    {f : Vertex → EuclideanSpace ℝ (Fin 3)} (hf : IsEdgeEmbedding S f)
    (hu : ∀ k k' r r', u k r = u k' r' → k = k') (hinj : ∀ k, Function.Injective (u k))
    (hS : ∀ k r, u k r ∈ S) (hadj : ∀ k r, Adjacent (u k r) (u k (r + 1))) (hm : ∀ k, 2 ≤ m k) :
    InjOn (Diagram.polygonPoint fun k r => f (u k r)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨⟨k, r⟩, s⟩ ⟨-, hs⟩ ⟨⟨k', r'⟩, t⟩ ⟨-, ht⟩ h
  simp only [Diagram.polygonPoint, Knot.polygonPath, AffineMap.lineMap_apply_module] at h
  -- an edge directed upwards, with its time
  have key : ∀ (j : Fin l) (q : Fin (m j + 1)) (x : ℝ), x ∈ Ico (0 : ℝ) 1 → ∃ a b y,
      Adjacent a b ∧ b.level = a.level + 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧
      (∃ p, u j p = a) ∧ (∃ p, u j p = b) ∧
      (1 - x) • f (u j q) + x • f (u j (q + 1)) = (1 - y) • f a + y • f b := by
    intro j q x hx
    rcases (hadj j q).level_eq_or with hl | hl
    · exact ⟨_, _, x, hadj j q, hl, ⟨hx.1, hx.2.le⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩
    · exact ⟨_, _, 1 - x, (hadj j q).symm, hl, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        ⟨_, rfl⟩, ⟨_, rfl⟩, by rw [sub_sub_cancel, add_comm]⟩
  obtain ⟨a, b, y, hab, hl, hy, ⟨pa, ha⟩, ⟨pb, hb⟩, e⟩ := key k r s hs
  obtain ⟨c, d, y', hcd, hl', hy', ⟨pc, hc⟩, ⟨pd, hd⟩, e'⟩ := key k' r' t ht
  have hk : k = k' := by
    rcases hf a (ha ▸ hS k pa) b (hb ▸ hS k pb) c (hc ▸ hS k' pc) d (hd ▸ hS k' pd) hab hcd hl hl'
        y hy y' hy' (e.symm.trans (h.trans e')) with
      ⟨rfl, -, -⟩ | ⟨w, ⟨-, rfl⟩ | ⟨-, rfl⟩, ⟨-, hw⟩ | ⟨-, hw⟩⟩
    · exact hu _ _ _ _ (ha.trans hc.symm)
    · exact hu _ _ _ _ (ha.trans (hw.trans hc.symm))
    · exact hu _ _ _ _ (ha.trans (hw.trans hd.symm))
    · exact hu _ _ _ _ (hb.trans (hw.trans hc.symm))
    · exact hu _ _ _ _ (hb.trans (hw.trans hd.symm))
  subst hk
  have hp := injOn_polygonPath_of_isEdgeEmbedding hf (hinj k) (hS k) (hadj k) (hm k)
    (mk_mem_prod (mem_univ r) hs) (mk_mem_prod (mem_univ r') ht)
    (by simpa only [Knot.polygonPath, AffineMap.lineMap_apply_module] using h)
  simp only [Prod.mk.injEq] at hp
  rw [hp.1, hp.2]

/-- Along a continuous motion through embedded drawings the class of disjoint lattice loops does
not change. -/
theorem nearIso_iff_of_forall_isEdgeEmbedding {S : Set Vertex}
    (f : ℝ → Vertex → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ v, ContinuousOn (fun s => f s v) (Icc 0 1))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, IsEdgeEmbedding S (f s))
    (hu : ∀ k k' r r', u k r = u k' r' → k = k') (hinj : ∀ k, Function.Injective (u k))
    (hS : ∀ k r, u k r ∈ S) (hadj : ∀ k r, Adjacent (u k r) (u k (r + 1))) (hm : ∀ k, 2 ≤ m k)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l} :
    Knot.NearIso (fun k => Diagram.polygonLoop fun r => f 0 (u k r)) L ↔
      Knot.NearIso (fun k => Diagram.polygonLoop fun r => f 1 (u k r)) L :=
  nearIso_iff_of_continuousOn (v := fun s k r => f s (u k r))
    (fun k => continuousOn_pi.2 fun r => hc (u k r))
    (fun s hs => injOn_polygonPoint_of_isEdgeEmbedding (hf s hs) hu hinj hS hadj hm)

/-- What is kept along motions through embeddings is kept from the lattice to its folded
drawing. -/
theorem iff_foldPoint {ε : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S)
    {P : (Vertex → EuclideanSpace ℝ (Fin 3)) → Prop}
    (hinv : ∀ f : ℝ → Vertex → EuclideanSpace ℝ (Fin 3),
      (∀ v, ContinuousOn (fun s => f s v) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsEdgeEmbedding S (f s)) → (P (f 0) ↔ P (f 1))) :
    P latticePoint ↔
      P fun v => spacePoint (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ)) := by
  have hbase := isEdgeEmbedding_latticePoint hε
  -- turn
  have h₁ := hinv (fun s v => turnMap s (latticePoint v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [turnMap, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => hbase.map _ (turnMap_injective hs))
  have e₁ : ∀ v, turnMap 0 (latticePoint v) = latticePoint v := fun v => by
    ext i; fin_cases i <;> simp [turnMap]
  -- shear
  have h₂ := hinv
    (fun s v => shearMap ε s (latticePoint v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [shearMap, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => hbase.map _ (shearMap_injective hε.1 hs))
  have e₂ : ∀ v, turnMap 1 (latticePoint v) = shearMap ε 0 (latticePoint v) := fun v => by
    ext i; fin_cases i <;> simp [turnMap, shearMap]
  have e₃ : ∀ v, shearMap ε 1 (latticePoint v) =
      spacePoint (foldPoint ε 0 (fun _ => 0) v) := fun v => by
    ext i
    fin_cases i <;> simp [shearMap, spacePoint, latticePoint, foldPoint, foldValue_zero,
      foldExponent, Vertex.level]
    ring
  -- fold
  have h₃ := hinv
    (fun s v => spacePoint (foldPoint ε s (fun _ => 0) v))
    (fun v => by
      exact (spacePoint.continuous_of_finiteDimensional.comp
        (((continuous_foldValue ε v).add continuous_const).prodMk continuous_const)).continuousOn)
    (fun s hs => (isEdgeEmbedding_foldPoint hε hs _).map _ spacePoint_injective)
  -- translate
  have h₄ := hinv
    (fun s v => spacePoint (foldPoint ε 1 (fun k => (s : ℂ) * foldTurn 1 k) v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [spacePoint, foldPoint, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s _ => (isEdgeEmbedding_foldPoint hε ⟨zero_le_one, le_rfl⟩ _).map _ spacePoint_injective)
  have e₄ : ∀ v, spacePoint (foldPoint ε 1 (fun k => ((1 : ℝ) : ℂ) * foldTurn 1 k) v) =
      spacePoint (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ)) := fun v => by
    rw [foldPoint, foldValue_one, Complex.ofReal_one, one_mul, sub_add_cancel]
  simp only [e₁, e₂, e₃, e₄, Complex.ofReal_zero, zero_mul] at h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- **From the lattice to two skew lines.**  There are positions following the straightening
order such that what is kept along motions through embeddings is kept from the lattice to the
drawing on two skew lines at these positions. -/
theorem exists_iff_joinVertex (S : Finset Vertex) :
    ∃ A : Vertex → ℝ, (∀ v ∈ S, ∀ w ∈ S, Precedes v w → A v < A w) ∧
      ∀ P : (Vertex → EuclideanSpace ℝ (Fin 3)) → Prop,
        (∀ f : ℝ → Vertex → EuclideanSpace ℝ (Fin 3),
          (∀ v, ContinuousOn (fun s => f s v) (Icc 0 1)) →
          (∀ s ∈ Icc (0 : ℝ) 1, IsEdgeEmbedding (S : Set Vertex) (f s)) →
          (P (f 0) ↔ P (f 1))) →
        (P latticePoint ↔ P (joinVertex A)) := by
  obtain ⟨ε, hε⟩ := exists_isSmallFor S
  set K := 1 + ∑ v ∈ S, |foldKey ε v| with hK
  have hK0 : 0 < K := by positivity
  set κ : Vertex → ℝ := fun v => foldKey ε v / K with hκdef
  have hκ : ∀ v ∈ (S : Set Vertex), |κ v| ≤ 1 := fun v hv => by
    rw [hκdef, abs_div, abs_of_pos hK0, div_le_one hK0, hK]
    linarith [Finset.single_le_sum (f := fun w => |foldKey ε w|)
      (fun w _ => abs_nonneg _) hv]
  have hlt : ∀ v ∈ (S : Set Vertex), ∀ w ∈ (S : Set Vertex), PrecedesInLevel v w → κ v < κ w :=
    fun v hv w hw h => div_lt_div_of_pos_right (foldKey_lt hε hv hw h) hK0
  have hinj : ∀ a ∈ (S : Set Vertex), ∀ b ∈ (S : Set Vertex), a.level = b.level → κ a = κ b →
      a = b := by
    intro a ha b hb hl he
    rcases precedes_or_eq_or_precedes a b with (h | ⟨-, h⟩) | h | (h | ⟨-, h⟩)
    · omega
    · exact absurd he (hlt a ha b hb h).ne
    · exact h
    · omega
    · exact absurd he (hlt b hb a ha h).ne'
  refine ⟨fun w => 2 * (κ w + 8 * w.level), fun v hv w hw h => ?_, fun P hinv => ?_⟩
  · rcases h with h | ⟨hl, h⟩
    · have h' : (v.level : ℝ) + 1 ≤ w.level := by exact_mod_cast h
      have := abs_le.1 (hκ v hv)
      have := abs_le.1 (hκ w hw)
      linarith
    · simp only [hl]
      linarith [hlt v hv w hw h]
  have hfold := iff_foldPoint hε hinv
  have hbase : IsEdgeEmbedding (S : Set Vertex)
      (fun v => (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ))) := by
    have e : foldPoint ε 1 (fun k => foldTurn 1 k) =
        fun v => (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ)) := funext fun v => by
      rw [foldPoint, foldValue_one, sub_add_cancel]
    exact e ▸ isEdgeEmbedding_foldPoint hε ⟨zero_le_one, le_rfl⟩ fun k => foldTurn 1 k
  have hscale : ∀ c : ℝ, 0 < c → Function.Injective (scalePlane c) := fun c hc p q e => by
    simp [scalePlane, Prod.ext_iff, hc.ne'] at e
    exact Prod.ext e.1 e.2
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) + s / K := by
    rintro s ⟨h0, h1⟩
    rcases h0.eq_or_lt with rfl | h0'
    · norm_num
    · have := div_pos h0' hK0
      linarith
  -- shrink
  have h₁ := hinv
    (fun s v => spacePoint
      (scalePlane ((1 - s) + s / K) (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ))))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [scalePlane, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => ((hbase.map _ (hscale _ (hpos s hs))).map _ spacePoint_injective))
  have e₁ : ∀ v, scalePlane (0 + 1 / K) (foldTurn 1 v.level * (foldKey ε v : ℂ),
      (v.level : ℝ)) = stretchPoint κ 0 1 0 v := fun v => by
    rw [stretchPoint_start]
    simp [scalePlane, hκdef, Complex.real_smul]
    ring
  -- push apart
  have h₂ := hinv
    (fun s v => spacePoint (stretchPoint κ s 1 0 v))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [stretchPoint, stretchCentre, stretchDir, Complex.mk_eq_add_mul_I]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_turn hκ hinj hs ⟨zero_le_one, le_rfl⟩
      (Or.inl rfl)).map _ spacePoint_injective)
  -- turn
  have h₃ := hinv
    (fun s v => spacePoint (stretchPoint κ 1 (1 - s) 0 v))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [stretchPoint, stretchCentre, stretchDir, Complex.mk_eq_add_mul_I]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_turn hκ hinj ⟨zero_le_one, le_rfl⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (Or.inr rfl)).map _ spacePoint_injective)
  -- slide
  have h₄ := hinv
    (fun s v => spacePoint (stretchPoint κ 1 0 s v))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [stretchPoint, stretchCentre, stretchDir, Complex.mk_eq_add_mul_I]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_slide hκ hinj hs.1).map _ spacePoint_injective)
  -- change coordinates
  have h₅ := hinv
    (fun s v => axesMap s (stretchPoint κ 1 0 1 v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [axesMap, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_slide hκ hinj zero_le_one).map _
      (axesMap_injective hs))
  have e₀ : ∀ p, scalePlane (1 + 0 / K) p = p := fun p => by simp [scalePlane]
  have e₅ : ∀ p, axesMap 0 p = spacePoint p := fun p => by
    ext i; fin_cases i <;> simp [axesMap, spacePoint]
  simp only [e₀, e₁, e₅, axesMap_stretchPoint, sub_zero, sub_self] at h₁ h₂ h₃ h₄ h₅
  exact hfold.trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))))

/-- **Disjoint lattice loops have the class of polygons through two skew lines**, at positions
that follow the straightening order. -/
theorem exists_nearIso_latticePoint_iff_joinVertex (S : Finset Vertex) :
    ∃ A : Vertex → ℝ, (∀ v ∈ S, ∀ w ∈ S, Precedes v w → A v < A w) ∧
      ∀ {l : ℕ} {m : Fin l → ℕ} {u : (k : Fin l) → Fin (m k + 1) → Vertex},
        (∀ k k' r r', u k r = u k' r' → k = k') → (∀ k, Function.Injective (u k)) →
        (∀ k r, u k r ∈ S) → (∀ k r, Adjacent (u k r) (u k (r + 1))) → (∀ k, 2 ≤ m k) →
        ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
          (Knot.NearIso (fun k => Diagram.polygonLoop fun r => latticePoint (u k r)) L ↔
            Knot.NearIso (fun k => Diagram.polygonLoop fun r => joinVertex A (u k r)) L) := by
  obtain ⟨A, hA, hiff⟩ := exists_iff_joinVertex S
  refine ⟨A, hA, @fun l m u hu hinj hS hadj hm L => hiff
    (fun g => Knot.NearIso (fun k => Diagram.polygonLoop fun r => g (u k r)) L) ?_⟩
  exact fun f hc hf => nearIso_iff_of_forall_isEdgeEmbedding f hc hf hu hinj hS hadj hm

end FloerLinks.Detection.LatticeLink

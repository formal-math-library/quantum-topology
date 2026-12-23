/-
Tangles in a slab that miss fixed vertical lines are string links in vertical position.
-/
import Canon.Lemmas.Links2.Proofs.StringLink.Isotopy
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle

/-!
# Tangles in a slab as string links over a punctured plane

The proofs about string links in a thickened surface work with tangles in the slab `ℝ² × [0, 1]`
that miss `h` fixed vertical lines. The surface in question is the plane without the `h` points
under the lines. Over it the tangles are the string links of `Clasper.StringLink` that are vertical
near their ends, and smooth families of tangles lead from one to the other exactly when the string
links are equivalent by an ambient isotopy.

## Main results

* `Published2.Links.SlabTangle.equiv`: the tangles are the string links in vertical position.
* `Published2.Links.SlabTangle.existsUnique_stringLink_eq_iff`: the string links traced by tangles.
* `Published2.Links.SlabTangle.joined_iff`, `Published2.Links.SlabTangle.isIsotopic_iff`: isotopy.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.SlabTangle

variable {n h : ℕ}

/-- The plane without the points under the `h` fixed lines. -/
def surface (n h : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := ⋂ j : Fin h, {!₂[((n + j : ℕ) : ℝ) + 1, 0]}ᶜ
  is_open' := isOpen_iInter_of_finite fun _ => isOpen_compl_singleton

/-- The point under a point of space lies in the punctured plane exactly when the point of space is
on none of the fixed lines. -/
theorem mem_surface_iff {p : EuclideanSpace ℝ (Fin 3)} :
    !₂[p 0, p 1] ∈ surface n h ↔ p ∉ Canon.fixedLines n h := by
  rw [surface, ← SetLike.mem_coe]
  simp [Canon.fixedLines]

/-- The vertical line over the `i`-th point misses the fixed lines. -/
theorem notMem_fixedLines (i : Fin n) (t : ℝ) :
    (!₂[(i : ℝ) + 1, 0, t] : EuclideanSpace ℝ (Fin 3)) ∉ Canon.fixedLines n h := by
  rintro ⟨j, hj, -⟩
  have h1 : (i : ℝ) = (n + j : ℕ) := by simpa using hj
  have h2 : (i : ℕ) = n + j := by exact_mod_cast h1
  have := i.2
  omega

/-- The points over which the arcs start and end. -/
def feet (n h : ℕ) : Fin n ↪ (𝓡 2).interior (surface n h) where
  toFun i := ⟨⟨!₂[(i : ℝ) + 1, 0], by
      simpa using mem_surface_iff.2 (notMem_fixedLines (h := h) i 0)⟩, by
    rw [ModelWithCorners.interior_eq_univ]
    trivial⟩
  inj' i j hij := by
    have h0 : ((i : ℕ) : ℝ) + 1 = (j : ℕ) + 1 := by
      simpa using congrArg (fun q : (𝓡 2).interior (surface n h) =>
        ((q : surface n h) : EuclideanSpace ℝ (Fin 2)) 0) hij
    exact Fin.ext (by exact_mod_cast add_right_cancel h0)

/-- The point of space over a point of the punctured plane at a given height. -/
def point (q : surface n h) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(q : EuclideanSpace ℝ (Fin 2)) 0, (q : EuclideanSpace ℝ (Fin 2)) 1, s]

theorem point_eq_iff {q q' : surface n h} {s s' : ℝ} :
    point q s = point q' s' ↔ q = q' ∧ s = s' := by
  refine ⟨fun h0 => ⟨Subtype.ext (PiLp.ext fun j => ?_), ?_⟩, fun h0 => by rw [h0.1, h0.2]⟩
  · fin_cases j
    · exact congrFun (congrArg WithLp.ofLp h0) 0
    · exact congrFun (congrArg WithLp.ofLp h0) 1
  · exact congrFun (congrArg WithLp.ofLp h0) 2

/-- A point over the punctured plane is on none of the fixed lines. -/
theorem point_notMem_fixedLines (q : surface n h) (s : ℝ) : point q s ∉ Canon.fixedLines n h := by
  rw [← mem_surface_iff]
  convert q.2 using 1
  ext j
  fin_cases j <;> rfl

/-- A map into the part of space over the punctured plane is smooth exactly when its two parts
are. -/
theorem contDiff_point_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → surface n h} {k : P → ℝ} :
    (ContDiff ℝ ∞ fun p => point (f p) (k p)) ↔
      ContMDiff 𝓘(ℝ, P) (𝓡 2) ∞ f ∧ ContDiff ℝ ∞ k := by
  rw [Manifold.contMDiff_opens_iff, contMDiff_iff_contDiff, contDiff_euclidean, contDiff_euclidean]
  refine ⟨fun h0 => ⟨fun j => ?_, h0 2⟩, fun h0 j => ?_⟩
  · fin_cases j
    · exact h0 0
    · exact h0 1
  · fin_cases j
    · exact h0.1 0
    · exact h0.1 1
    · exact h0.2

/-- The coordinates of a velocity in Euclidean space. -/
theorem deriv_coord {m : ℕ} {p : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hp : DifferentiableAt ℝ p t) (k : Fin m) : deriv (fun s => p s k) t = deriv p t k :=
  ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    hp.hasDerivAt).deriv

/-- A curve over the punctured plane is stationary exactly when both its parts are. -/
theorem deriv_point_eq_zero_iff {σ : ℝ → surface n h} (hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ σ)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (t : ℝ) :
    deriv (fun t => point (σ t) (k t)) t = 0 ↔
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t = 0 ∧ deriv k t = 0 := by
  have hd : DifferentiableAt ℝ (fun s => (σ s : EuclideanSpace ℝ (Fin 2))) t :=
    ((Manifold.contMDiff_opens_iff.1 hσ).contDiff.differentiable (by simp)).differentiableAt
  have hp : DifferentiableAt ℝ (fun s => point (σ s) (k s)) t :=
    ((contDiff_point_iff.2 ⟨hσ, hk⟩).differentiable (by simp)).differentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Subtype.val ∘ σ) t = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t := by
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hσ.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
    rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t =
      fderiv ℝ (fun s => (σ s : EuclideanSpace ℝ (Fin 2))) t := h1.symm.trans mfderiv_eq_fderiv
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t = 0 ↔
      deriv (fun s => (σ s : EuclideanSpace ℝ (Fin 2))) t = 0 := by
    refine ⟨fun h0 => ?_, fun h0 => h2.trans (ContinuousLinearMap.ext_ring h0)⟩
    rw [← fderiv_apply_one_eq_deriv, ← h2, h0]
    rfl
  have h4 : ∀ {m : ℕ} (v : EuclideanSpace ℝ (Fin m)), v = 0 ↔ ∀ j, v j = 0 := fun v =>
    ⟨fun h0 j => by rw [h0]; rfl, fun h0 => PiLp.ext h0⟩
  rw [h3, h4, h4]
  simp only [← deriv_coord hd, ← deriv_coord hp]
  refine ⟨fun h0 => ⟨fun j => ?_, h0 2⟩, fun h0 j => ?_⟩
  · fin_cases j
    · exact h0 0
    · exact h0 1
  · fin_cases j
    · exact h0.1 0
    · exact h0.1 1
    · exact h0.2

/-- Outside the slab the curve of an arc is vertical. -/
theorem toFun_of_notMem (γ : Canon.SlabTangle n h) (i : Fin n) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    γ.toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  refine hv i t ?_
  rcases le_or_gt t 0 with h0 | h0
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith [not_lt.1 fun h1 => ht ⟨h0, h1⟩])

/-- Two tangles with the same arcs are equal. -/
theorem eq_of_eqOn {γ γ' : Canon.SlabTangle n h}
    (h0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun i t = γ'.toFun i t) : γ = γ' := by
  have h1 : γ.toFun = γ'.toFun := by
    funext i t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact h0 i t (Ioo_subset_Icc_self ht)
    · rw [toFun_of_notMem γ i ht, toFun_of_notMem γ' i ht]
  cases γ
  cases γ'
  cases h1
  rfl

/-- The curve in the punctured plane under an arc. -/
def strand (γ : Canon.SlabTangle n h) (i : Fin n) (t : ℝ) : surface n h :=
  ⟨!₂[γ.toFun i t 0, γ.toFun i t 1], mem_surface_iff.2 (by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact γ.avoids i t (Ioo_subset_Icc_self ht)
    · rw [toFun_of_notMem γ i ht]
      exact notMem_fixedLines i t)⟩

theorem point_strand (γ : Canon.SlabTangle n h) (i : Fin n) (t : ℝ) :
    point (strand γ i t) (γ.toFun i t 2) = γ.toFun i t :=
  PiLp.ext fun j => by fin_cases j <;> rfl

theorem strand_eq_iff (γ : Canon.SlabTangle n h) (i : Fin n) (t : ℝ) :
    strand γ i t = (feet n h i : surface n h) ∧ γ.toFun i t 2 = t ↔
      γ.toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  rw [← point_eq_iff, point_strand]
  rfl

/-- A tangle in the slab is a string link in vertical position. -/
theorem isVerticalStringLink (γ : Canon.SlabTangle n h) :
    Clasper.IsVerticalStringLink (𝓡 2) (feet n h) (strand γ) fun i t => γ.toFun i t 2 := by
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (strand γ i) ∧ ContDiff ℝ ∞ fun t => γ.toFun i t 2 :=
    fun i => contDiff_point_iff.1 (by simpa only [point_strand] using γ.smooth i)
  have hout : ∀ i, ∀ t ∉ Ioo (0 : ℝ) 1, γ.toFun i t 2 = t := fun i t ht => by
    simp [toFun_of_notMem γ i ht]
  refine ⟨fun i => (hs i).1, fun i => (hs i).2, ?_, fun i t => ?_, fun i t h0 h1 =>
    γ.mem_slab i t ⟨h0, h1⟩, fun i t => ?_, fun i j t t' hst hht => ?_⟩
  · obtain ⟨δ, hδ, hv⟩ := γ.vertical
    exact ⟨δ / 2, half_pos hδ, fun i t ht => (strand_eq_iff γ i t).2
      (hv i t (ht.imp (fun ht => by linarith) fun ht => by linarith))⟩
  · rw [ModelWithCorners.interior_eq_univ]
    trivial
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · by_contra! h0
      refine γ.deriv_ne_zero i t ht ?_
      simpa only [point_strand] using (deriv_point_eq_zero_iff (hs i).1 (hs i).2 t).2 h0
    · refine Or.inr ?_
      have : (fun s => γ.toFun i s 2) =ᶠ[𝓝 t] id := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
        exact hout i s fun h0 => hs (Ioo_subset_Icc_self h0)
      rw [this.deriv_eq, deriv_id]
      exact one_ne_zero
  · have h0 := point_eq_iff.2 ⟨hst, hht⟩
    rw [point_strand, point_strand] at h0
    by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> by_cases ht' : t' ∈ Ioo (0 : ℝ) 1
    · exact γ.injective i j t (Ioo_subset_Icc_self ht) t' (Ioo_subset_Icc_self ht') h0
    · have h1 := γ.mem_slab i t ht
      rw [h0, hout j t' ht'] at h1
      exact absurd h1 ht'
    · have h1 := γ.mem_slab j t' ht'
      rw [← h0, hout i t ht] at h1
      exact absurd h1 ht
    · rw [toFun_of_notMem γ i ht, toFun_of_notMem γ j ht'] at h0
      obtain ⟨h1, h2⟩ := (point_eq_iff (q := (feet n h i : surface n h))
        (q' := (feet n h j : surface n h))).1 h0
      exact ⟨(feet n h).injective (Subtype.ext h1), h2⟩

/-- Tangles in the slab that miss `h` fixed lines are the string links in vertical position over
the plane without `h` points. -/
def equiv : Canon.SlabTangle n h ≃ Clasper.VerticalStringLink (𝓡 2) (feet n h) where
  toFun γ := ⟨(strand γ, fun i t => γ.toFun i t 2), isVerticalStringLink γ⟩
  invFun γ :=
    { toFun := fun i t => point (γ.strand i t) (γ.height i t)
      smooth := fun i => contDiff_point_iff.2 ⟨γ.contMDiff_strand i, γ.contDiff_height i⟩
      deriv_ne_zero := fun i t _ h0 => by
        obtain ⟨h1, h2⟩ :=
          (deriv_point_eq_zero_iff (γ.contMDiff_strand i) (γ.contDiff_height i) t).1 h0
        exact (γ.velocity_ne_zero i t).elim (fun h => h h1) fun h => h h2
      vertical := by
        obtain ⟨ε, hε, -, hc⟩ := γ.exists_collar
        exact ⟨ε, hε, fun i t ht => point_eq_iff.2 (hc i t (ht.imp le_of_lt le_of_lt))⟩
      mem_slab := fun i t ht => γ.height_mem_Ioo i ht.1 ht.2
      injective := fun i j t _ t' _ h0 =>
        γ.eq_of_eq (point_eq_iff.1 h0).1 (point_eq_iff.1 h0).2
      avoids := fun i t _ => point_notMem_fixedLines _ _ }
  left_inv γ := eq_of_eqOn fun i t _ => point_strand γ i t
  right_inv γ := Clasper.VerticalStringLink.ext (fun i t => Subtype.ext (PiLp.ext fun j => by
    fin_cases j <;> rfl)) fun i t => rfl

/-- Tangles in the slab are joined by a smooth family exactly when they are isotopic as string links
in vertical position. -/
theorem joined_iff_isotopic {γ γ' : Canon.SlabTangle n h} :
    γ.Joined γ' ↔ (equiv γ).Isotopic (equiv γ') := by
  constructor
  · rintro ⟨Ψ, hs, ⟨δ, hδ, hv⟩, he⟩
    have hs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => strand (Ψ q.1) i q.2) ∧
        ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2 2 := fun i =>
      contDiff_point_iff.1 (by simpa only [point_strand] using hs i)
    exact ⟨fun u => equiv (Ψ u), ⟨⟨δ / 2, half_pos hδ, fun u i t ht => (strand_eq_iff (Ψ u) i t).2
      (hv u i t (ht.imp (fun ht => by linarith) fun ht => by linarith))⟩, fun i => (hs' i).1,
      fun i => (hs' i).2⟩, congrArg equiv (eq_of_eqOn fun i t ht => (he i t ht).1),
      congrArg equiv (eq_of_eqOn fun i t ht => (he i t ht).2)⟩
  · rintro ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, h0, h1⟩
    exact ⟨fun u => equiv.symm (Γ u), fun i => contDiff_point_iff.2 ⟨hs i, hh i⟩,
      ⟨ε, hε, fun u i t ht => point_eq_iff.2 (hc u i t (ht.imp le_of_lt le_of_lt))⟩,
      fun i t _ => by simp [h0, h1]⟩

/-- The string link in the thickened punctured plane that a tangle traces. -/
def stringLink (γ : Canon.SlabTangle n h) :
    Clasper.StringLink (𝓡 2) fun i => (feet n h i : surface n h) :=
  (equiv γ).toStringLink

/-- The arcs of the string link are the arcs of the tangle. -/
theorem stringLink_arc (γ : Canon.SlabTangle n h) (i : Fin n) (t : unitInterval) :
    point ((stringLink γ).arc i t).1 ((stringLink γ).arc i t).2 = γ.toFun i t := by
  have h0 := (equiv γ).coe_toStringLink_arc_snd i t
  rw [stringLink, h0]
  exact point_strand γ i t

/-- **Tangles are string links.** A string link over the punctured plane is traced by a tangle in
the slab exactly when it is vertical near both ends, with the height as parameter there. The tangle
is then unique. -/
theorem existsUnique_stringLink_eq_iff
    (L : Clasper.StringLink (𝓡 2) fun i => (feet n h i : surface n h)) :
    (∃! γ : Canon.SlabTangle n h, stringLink γ = L) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ i (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ t →
        L.arc i t = ((feet n h i : surface n h), t) := by
  rw [← VerticalStringLink.exists_toStringLink_eq_iff]
  constructor
  · rintro ⟨γ, hγ, -⟩
    exact ⟨equiv γ, hγ⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨equiv.symm γ, by simp [stringLink], fun γ' hγ' => by
      rw [← VerticalStringLink.toStringLink_injective hγ', Equiv.symm_apply_apply]⟩

/-- **Smooth families are ambient isotopies.** Tangles in the slab are joined by a smooth family
exactly when their string links are equivalent by an ambient isotopy relative to the end points. -/
theorem joined_iff {γ γ' : Canon.SlabTangle n h} :
    γ.Joined γ' ↔ (stringLink γ).Equivalent (stringLink γ') := by
  rw [joined_iff_isotopic, VerticalStringLink.isotopic_iff_equivalent (by simp)]
  rfl

/-- The same for chains of smooth families. -/
theorem isIsotopic_iff {γ γ' : Canon.SlabTangle n h} :
    γ.IsIsotopic γ' ↔ (stringLink γ).Equivalent (stringLink γ') := by
  refine ⟨fun h0 => ?_, fun h0 => .rel _ _ (joined_iff.2 h0)⟩
  induction h0 with
  | rel _ _ h0 => exact joined_iff.1 h0
  | refl _ => exact .refl _
  | symm _ _ _ h0 => exact h0.symm
  | trans _ _ _ _ _ h0 h1 => exact h0.trans h1

end Published2.Links.SlabTangle

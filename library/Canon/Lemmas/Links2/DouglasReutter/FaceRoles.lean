import Canon.Lemmas.CraneYetter.CofaceRoles
import Canon.Lemmas.Links2.DouglasReutter.BoundaryPair
import Canon.Lemmas.Links2.DouglasReutter.OrdSimplex
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The roles of an interior tetrahedron in the 4-simplices on it

In an oriented complex of dimension four in which at most two 4-simplices lie on a tetrahedron, a
tetrahedron outside the boundary lies on no 4-simplex, or on exactly two, which induce opposite
orientations on it.

* `Published2.DouglasReutter.isFaceOf_iff`: the faces of a 4-simplex, by their sets of vertices.
* `Published2.DouglasReutter.not_isFaceOf_or_exists`: the roles of an interior tetrahedron.
-/

open PreAbstractSimplicialComplex CraneYetter

namespace Published2.DouglasReutter

variable {V : Type*} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}

/-- The face of an ordered 4-simplex that omits the vertex `i`. -/
def faceAt (μ : K.OrdFourSimplex) : Fin 5 → K.OrdTetrahedron :=
  ![μ.face0, μ.face1, μ.face2, μ.face3, μ.face4]

/-- The vertices of a 4-simplex are distinct and increasing. -/
theorem strictMono_toFun (μ : K.OrdFourSimplex) : StrictMono μ.toFun := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  exacts [μ.2.1, μ.2.2.1, μ.2.2.2.1, μ.2.2.2.2.1]

/-- The vertices of a face in order. -/
theorem toFun_faceAt (μ : K.OrdFourSimplex) (i : Fin 5) (l : Fin 4) :
    (faceAt μ i).toFun l = μ.toFun (i.succAbove l) := by
  fin_cases i <;> fin_cases l <;> rfl

/-- The set of vertices of a 4-simplex. -/
theorem support_fourSimplex (μ : K.OrdFourSimplex) :
    (OrdSimplex.fourSimplex μ).support = Finset.univ.image μ.toFun := by
  ext x
  simp [OrdSimplex.support, OrdFourSimplex.toFun, Fin.exists_fin_succ, eq_comm]

/-- The set of vertices of a tetrahedron. -/
theorem support_tetrahedron (κ : K.OrdTetrahedron) :
    (OrdSimplex.tetrahedron κ).support = Finset.univ.image κ.toFun := by
  ext x
  simp [OrdSimplex.support, OrdTetrahedron.toFun, Fin.exists_fin_succ, eq_comm]

/-- A 4-simplex has five vertices. -/
theorem card_support_fourSimplex (μ : K.OrdFourSimplex) :
    (OrdSimplex.fourSimplex μ).support.card = 5 := by
  rw [support_fourSimplex, Finset.card_image_of_injective _ (strictMono_toFun μ).injective]
  rfl

/-- A tetrahedron has four vertices. -/
theorem card_support_tetrahedron (κ : K.OrdTetrahedron) :
    (OrdSimplex.tetrahedron κ).support.card = 4 := by
  have hκ : StrictMono κ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [κ.2.1, κ.2.2.1, κ.2.2.2.1]
  rw [support_tetrahedron, Finset.card_image_of_injective _ hκ.injective]
  rfl

/-- The faces of a 4-simplex are those that omit one of its vertices. -/
theorem isFaceOf_iff_exists {κ : K.OrdTetrahedron} {μ : K.OrdFourSimplex} :
    IsFaceOf κ μ ↔ ∃ i, faceAt μ i = κ := by
  simp [IsFaceOf, faceAt, Fin.exists_fin_succ]

/-- A tetrahedron is a face of a 4-simplex exactly when its vertices are vertices of it. -/
theorem isFaceOf_iff {κ : K.OrdTetrahedron} {μ : K.OrdFourSimplex} :
    IsFaceOf κ μ ↔ (OrdSimplex.tetrahedron κ).support ⊆ (OrdSimplex.fourSimplex μ).support := by
  rw [isFaceOf_iff_exists]
  constructor
  · rintro ⟨i, rfl⟩
    rw [support_tetrahedron, support_fourSimplex]
    exact Finset.image_subset_iff.2 fun l _ =>
      toFun_faceAt μ i l ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro h
    obtain ⟨x, hx, hxκ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (OrdSimplex.tetrahedron κ).support.card < (OrdSimplex.fourSimplex μ).support.card by
        rw [card_support_tetrahedron, card_support_fourSimplex]; norm_num)
    rw [support_fourSimplex] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨i, ?_⟩
    have : OrdSimplex.tetrahedron (faceAt μ i) = OrdSimplex.tetrahedron κ := by
      refine OrdSimplex.support_injective (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy
        have hy' := h hy
        rw [support_fourSimplex] at hy'
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy'
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun h => hxκ (h ▸ hy))
        rw [support_tetrahedron, ← toFun_faceAt]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [card_support_tetrahedron, card_support_tetrahedron]
    simpa using this

variable (oK : K.realization.Orientation 4)

/-- The sign of a 4-simplex with its vertices in increasing order. -/
noncomputable def orderSign (μ : K.OrdFourSimplex) : ℤ :=
  oK.toFun fun i => Finsupp.single (μ.toFun i) 1

/-- The sign of a 4-simplex is `1` or `-1`. -/
theorem orderSign_eq_one_or (μ : K.OrdFourSimplex) : orderSign oK μ = 1 ∨ orderSign oK μ = -1 := by
  refine oK.toFun_eq_one_or _ ⟨(Geometry.SimplicialComplex.single_one_injective).comp
    (strictMono_toFun μ).injective, ?_⟩
  have : Finset.univ.image (fun i => Finsupp.single (μ.toFun i) (1 : ℝ)) =
      (Finset.univ.image μ.toFun).image fun x => Finsupp.single x (1 : ℝ) := by
    rw [Finset.image_image]
    rfl
  rw [this, ← support_fourSimplex]
  exact (Geometry.SimplicialComplex.image_single_mem_faces_onFinsupp _ _).2
    (OrdSimplex.support_mem _)

/-- The sign of a 4-simplex with the vertex `i` in front. -/
theorem toFun_cons (μ : K.OrdFourSimplex) (i : Fin 5) :
    oK.toFun (Fin.cons (Finsupp.single (μ.toFun i) 1)
      fun l => Finsupp.single ((faceAt μ i).toFun l) 1) = (-1) ^ (i : ℕ) * orderSign oK μ := by
  have : (Fin.cons (Finsupp.single (μ.toFun i) (1 : ℝ))
      fun l => Finsupp.single ((faceAt μ i).toFun l) 1 : Fin 5 → V →₀ ℝ) =
        (fun j => Finsupp.single (μ.toFun j) 1) ∘ i.cycleRange.symm := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp [toFun_faceAt]
  rw [this, oK.toFun_comp_perm]
  simp [orderSign]

/-- A 4-simplex induces on its `i`-th face the orientation of the vertex order when its sign is
`(-1) ^ i`. -/
theorem isBasisFace_faceAt (μ : K.OrdFourSimplex) (i : Fin 5)
    (h : (-1) ^ (i : ℕ) * orderSign oK μ = 1) :
    IsBasisFace (orderSign oK μ = 1) (faceAt μ i) μ := by
  unfold IsBasisFace
  rcases orderSign_eq_one_or oK μ with h' | h' <;> rw [h'] at h ⊢ <;> fin_cases i <;>
    simp [faceAt] at h ⊢

/-- A 4-simplex induces on its `i`-th face the orientation opposite to the vertex order when its
sign is `-(-1) ^ i`. -/
theorem isDualFace_faceAt (μ : K.OrdFourSimplex) (i : Fin 5)
    (h : (-1) ^ (i : ℕ) * orderSign oK μ = -1) :
    IsDualFace (orderSign oK μ = 1) (faceAt μ i) μ := by
  unfold IsDualFace
  rcases orderSign_eq_one_or oK μ with h' | h' <;> rw [h'] at h ⊢ <;> fin_cases i <;>
    simp [faceAt] at h ⊢

/-- Two different 4-simplices on a tetrahedron induce opposite orientations on it. -/
theorem neg_one_pow_mul_orderSign_eq {μ ν : K.OrdFourSimplex} (hμν : μ ≠ ν) {i j : Fin 5}
    (hij : faceAt μ i = faceAt ν j) :
    (-1) ^ (i : ℕ) * orderSign oK μ = -((-1) ^ (j : ℕ) * orderSign oK ν) := by
  rw [← toFun_cons, ← toFun_cons, hij]
  have hμ := toFun_cons oK μ i
  have hface : ∀ (ξ : K.OrdFourSimplex) (l : Fin 5), K.realization.IsOrderedFace
      (Fin.cons (Finsupp.single (ξ.toFun l) 1)
        fun m => Finsupp.single ((faceAt ξ l).toFun m) 1 : Fin 5 → V →₀ ℝ) := fun ξ l => by
    by_contra hn
    have h0 := toFun_cons oK ξ l
    rw [oK.toFun_eq_zero _ hn] at h0
    rcases orderSign_eq_one_or oK ξ with h | h <;> rw [h] at h0 <;> fin_cases l <;> simp at h0
  refine oK.opposite _ _ _ (fun h => hμν ?_) ?_ (hij ▸ hface μ i) (hface ν j)
  · have hv : μ.toFun i = ν.toFun j := Geometry.SimplicialComplex.single_one_injective h
    have : OrdSimplex.fourSimplex μ = OrdSimplex.fourSimplex ν := by
      refine OrdSimplex.support_injective ?_
      have key : ∀ (ξ : K.OrdFourSimplex) (l : Fin 5), (OrdSimplex.fourSimplex ξ).support =
          insert (ξ.toFun l) (OrdSimplex.tetrahedron (faceAt ξ l)).support := fun ξ l => by
        rw [support_fourSimplex, support_tetrahedron]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, toFun_faceAt]
        constructor
        · rintro ⟨m, rfl⟩
          rcases eq_or_ne m l with rfl | hm
          · exact Or.inl rfl
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hm
            exact Or.inr ⟨m, rfl⟩
        · rintro (rfl | ⟨m, rfl⟩)
          exacts [⟨l, rfl⟩, ⟨_, rfl⟩]
      rw [key μ i, key ν j, hij, hv]
    simpa using this
  · have : Finset.univ.image (fun m => Finsupp.single ((faceAt ν j).toFun m) (1 : ℝ)) =
        (OrdSimplex.tetrahedron (faceAt ν j)).support.image fun x => Finsupp.single x (1 : ℝ) := by
      rw [support_tetrahedron, Finset.image_image]
      rfl
    rw [this]
    exact (Geometry.SimplicialComplex.image_single_mem_faces_onFinsupp _ _).2
      (OrdSimplex.support_mem _)

/-- In a finite oriented complex with at most two 4-simplices on a tetrahedron, a tetrahedron
outside a subcomplex that contains the boundary lies on no 4-simplex, or on exactly two, one of
which induces on it the orientation of the vertex order and the other the opposite one. -/
theorem not_isFaceOf_or_exists (hK : IsBoundaryPair K L) {κ : K.OrdTetrahedron} (hκ : (OrdSimplex.tetrahedron κ).support ∉ L.faces) :
    (∀ μ, ¬ IsFaceOf κ μ) ∨ ∃ μ₁ μ₂ : K.OrdFourSimplex, μ₁ ≠ μ₂ ∧
      IsBasisFace (orderSign oK μ₁ = 1) κ μ₁ ∧ IsDualFace (orderSign oK μ₂ = 1) κ μ₂ ∧
      ∀ μ, μ ≠ μ₁ → μ ≠ μ₂ → ¬ IsFaceOf κ μ := by
  obtain ⟨hfin, -, hbd, h2⟩ := hK
  have hmem := OrdSimplex.support_mem (OrdSimplex.tetrahedron κ)
  have hcard := card_support_tetrahedron κ
  set F := {u | u ∈ K.faces ∧ (OrdSimplex.tetrahedron κ).support ⊆ u ∧ u.card = 5} with hF
  have hFfin : F.Finite := hfin.subset fun u hu => hu.1
  have hFμ : ∀ u ∈ F, ∃ μ : K.OrdFourSimplex, (OrdSimplex.fourSimplex μ).support = u := by
    rintro u ⟨hu, -, huc⟩
    obtain ⟨σ, rfl⟩ := OrdSimplex.exists_support_eq hu huc.le
    cases σ with
    | fourSimplex μ => exact ⟨μ, rfl⟩
    | vertex v => simp [OrdSimplex.support] at huc
    | edge e => exact absurd huc (ne_of_lt ((Finset.card_le_two).trans_lt (by norm_num)))
    | triangle t => exact absurd huc (ne_of_lt ((Finset.card_le_three).trans_lt (by norm_num)))
    | tetrahedron κ' => rw [card_support_tetrahedron] at huc; norm_num at huc
  have hface : ∀ μ, IsFaceOf κ μ ↔ (OrdSimplex.fourSimplex μ).support ∈ F := fun μ =>
    isFaceOf_iff.trans ⟨fun h => ⟨OrdSimplex.support_mem _, h, card_support_fourSimplex μ⟩,
      fun h => h.2.1⟩
  have hle : F.ncard ≤ 2 := h2 _ hmem hcard
  have h3 : F.ncard = 0 ∨ F.ncard = 1 ∨ F.ncard = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Set.ncard_eq_zero hFfin] at h0
    exact Or.inl fun μ hμ => by simpa [h0] using (hface μ).1 hμ
  · obtain ⟨u, hu⟩ := Set.ncard_eq_one.1 h1
    refine absurd (hbd ⟨(K.isRelLowerSet_faces hmem).1, _, hmem, subset_rfl, hcard, u, ?_, ?_⟩) hκ
    · exact (show u ∈ F from hu ▸ rfl)
    · intro u' hu'
      exact (show u' ∈ ({u} : Set _) from hu ▸ hu')
  · right
    obtain ⟨u, u', hne, hF'⟩ := Set.ncard_eq_two.1 h2
    obtain ⟨μ, rfl⟩ := hFμ u (hF' ▸ Or.inl rfl)
    obtain ⟨ν, rfl⟩ := hFμ u' (hF' ▸ Or.inr rfl)
    obtain ⟨i, hi⟩ := isFaceOf_iff_exists.1 ((hface μ).2 (hF' ▸ Or.inl rfl))
    obtain ⟨j, hj⟩ := isFaceOf_iff_exists.1 ((hface ν).2 (hF' ▸ Or.inr rfl))
    have hμν : μ ≠ ν := fun h => hne (h ▸ rfl)
    have hs := neg_one_pow_mul_orderSign_eq oK hμν (hi.trans hj.symm)
    have hoth : ∀ ξ, ξ ≠ μ → ξ ≠ ν → ¬ IsFaceOf κ ξ := fun ξ h1 h2 hξ => by
      have := (hface ξ).1 hξ
      rw [hF'] at this
      rcases this with h | h
      · exact h1 (by simpa using OrdSimplex.support_injective h)
      · exact h2 (by simpa using OrdSimplex.support_injective h)
    have hone : (-1) ^ (j : ℕ) * orderSign oK ν = 1 ∨ (-1) ^ (j : ℕ) * orderSign oK ν = -1 := by
      rcases orderSign_eq_one_or oK ν with h | h <;>
        rcases neg_one_pow_eq_or ℤ (j : ℕ) with h' | h' <;> rw [h, h'] <;> simp
    rcases hone with h | h
    · rw [h] at hs
      exact ⟨ν, μ, hμν.symm, hj ▸ isBasisFace_faceAt oK ν j h, hi ▸ isDualFace_faceAt oK μ i hs,
        fun ξ h1 h2 => hoth ξ h2 h1⟩
    · rw [h, neg_neg] at hs
      exact ⟨μ, ν, hμν, hi ▸ isBasisFace_faceAt oK μ i hs, hj ▸ isDualFace_faceAt oK ν j h, hoth⟩

end Published2.DouglasReutter

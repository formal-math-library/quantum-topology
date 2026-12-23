/-
Maps of semi-simplicial smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Vanishing

/-!
# Maps of truncated semi-simplicial varieties

## Main definitions

* `FurtherTheory.weightFiltration`: the weights of a projective variety, as its vanishing filtration.
* `FurtherTheory.vertexValues D c`: the values of a function `c` on the level `0` at the vertices of
  the points of the other levels.

## Main results

* `FurtherTheory.exists_realisation_comp_eq`: maps of truncated semi-simplicial varieties over `Z`
  give maps of their realisations over `Z`.
* `FurtherTheory.vertexValues_face`: a face leaves out a vertex.
-/

open AlgebraicTopology Module Module.Grassmannian Topology

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- The weight filtration of a projective variety, in the form of its vanishing filtration. -/
noncomputable abbrev weightFiltration [FiniteDimensional ℂ V]
    (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) (hZ : IsZariskiClosedPair Z) (i : ℕ) :
    IncreasingFiltration ℚ (singularCohomologyB ℚ Z ℚ i) :=
  FurtherNotions.vanishingFiltration Z hZ i

/-- A continuous map of semi-simplicial varieties over `Z` gives a map of realisations over `Z`. -/
theorem exists_realisation_comp_eq {r r' : ℕ} (h : r ≤ r') (D : SmoothTruncation Z r)
    (E : SmoothTruncation Z r')
    (f : ∀ (p : ℕ) (hp : p < r), (D.obj ⟨p, hp⟩).points → (E.obj ⟨p, hp.trans_le h⟩).points)
    (hf : ∀ p hp, Continuous (f p hp))
    (hface : ∀ p hp i x, E.face p (hp.trans_le h) i (f (p + 1) hp x) =
      f p (Nat.lt_of_succ_lt hp) (D.face p hp i x))
    (hbase : ∀ p hp x, E.toBase ⟨p, hp.trans_le h⟩ (f p hp x) = D.toBase ⟨p, hp⟩ x) :
    ∃ φ : C(D.Realisation, E.Realisation), E.realisationMap.comp φ = D.realisationMap := by
  refine ⟨⟨Quot.map (fun u => ⟨⟨u.1.1, u.1.2.trans_le h⟩, f u.1.1 u.1.2 u.2.1, u.2.2⟩) ?_,
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun p => ?_))⟩, ?_⟩
  · rintro _ _ ⟨p, hp, i, x, t, rfl, rfl⟩
    exact ⟨p, hp.trans_le h, i, f (p + 1) hp x, t, rfl, by rw [hface]⟩
  · exact (continuous_sigmaMk
    (σ := fun p : Fin r' => (E.obj p).points × stdSimplex ℝ (Fin (p.1 + 1)))
      (i := ⟨p.1, p.2.trans_le h⟩)).comp (((hf p.1 p.2).comp continuous_fst).prodMk continuous_snd)
  · ext u : 1
    exact Quot.inductionOn u fun u => hbase u.1.1 u.1.2 u.2.1

section Vertices

variable {r m : ℕ} (D : SmoothTruncation Z r) (c : ∀ h : 0 < r, (D.obj ⟨0, h⟩).points → Fin m)

/-- The values of `c` at the vertices of a point of the level `p`. -/
def vertexValues : ∀ (p : ℕ) (hp : p < r), (D.obj ⟨p, hp⟩).points → Fin (p + 1) → Fin m
  | 0, hp, x => fun _ => c hp x
  | p + 1, hp, x => Fin.snoc (α := fun _ => Fin m)
      (vertexValues p (Nat.lt_of_succ_lt hp) (D.face p hp (Fin.last _) x))
      (vertexValues p (Nat.lt_of_succ_lt hp) (D.face p hp 0 x) (Fin.last _))

theorem vertexValues_castSucc (p : ℕ) (hp : p + 1 < r) (x : (D.obj ⟨p + 1, hp⟩).points)
    (j : Fin (p + 1)) : vertexValues D c (p + 1) hp x j.castSucc =
      vertexValues D c p (Nat.lt_of_succ_lt hp) (D.face p hp (Fin.last _) x) j :=
  Fin.snoc_castSucc (α := fun _ => Fin m) _ _ j

theorem vertexValues_last (p : ℕ) (hp : p + 1 < r) (x : (D.obj ⟨p + 1, hp⟩).points) :
    vertexValues D c (p + 1) hp x (Fin.last _) =
      vertexValues D c p (Nat.lt_of_succ_lt hp) (D.face p hp 0 x) (Fin.last _) :=
  Fin.snoc_last (α := fun _ => Fin m) _ _

/-- A face leaves out a vertex. -/
theorem vertexValues_face (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2))
    (x : (D.obj ⟨p + 1, hp⟩).points) (j : Fin (p + 1)) :
    vertexValues D c p (Nat.lt_of_succ_lt hp) (D.face p hp i x) j =
      vertexValues D c (p + 1) hp x (i.succAbove j) := by
  induction p with
  | zero =>
    obtain rfl : j = Fin.last 0 := by omega
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [Fin.succAbove_zero_apply, Fin.succ_last, vertexValues_last]
    · obtain rfl : i = Fin.last 0 := by omega
      rw [Fin.succ_last, Fin.succAbove_last_apply, vertexValues_castSucc]
  | succ p ih =>
    induction i using Fin.lastCases with
    | last => rw [Fin.succAbove_last_apply, vertexValues_castSucc]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have hlast : ∀ {n : ℕ} (k : Fin (n + 1)), k.castSucc.succAbove (Fin.last n) = Fin.last _ :=
          fun k => (Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2
            (Fin.le_last k))).trans (Fin.succ_last _)
        rw [hlast, vertexValues_last D c (p + 1) hp]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rfl
        · rw [vertexValues_last, ← Fin.succ_castSucc, D.face_face p hp 0 i.castSucc (Fin.zero_le _),
          ih,
            hlast]
          rfl
      | cast j =>
        rw [Fin.castSucc_succAbove_castSucc, vertexValues_castSucc, vertexValues_castSucc, ← ih,
          ← Fin.succ_last (p + 1), D.face_face p hp i (Fin.last _) (Fin.le_last _)]

theorem isLocallyConstant_vertexValues (hc : ∀ h, IsLocallyConstant (c h)) (p : ℕ) (hp : p < r) :
    IsLocallyConstant (vertexValues D c p hp) := by
  induction p with
  | zero => exact (hc hp).comp fun i _ => i
  | succ p ih =>
    have h₁ := (ih (Nat.lt_of_succ_lt hp)).comp_continuous (D.continuous_face p hp (Fin.last _))
    have h₂ := (ih (Nat.lt_of_succ_lt hp)).comp_continuous (D.continuous_face p hp 0)
    exact h₁.comp₂ h₂ fun I J => Fin.snoc (α := fun _ => Fin m) I (J (Fin.last _))

/-- What holds for the values of `c` at the image in `Z` holds for its values at the vertices. -/
theorem vertexValues_mem {P : Fin m → Z → Prop} (h : ∀ h x, P (c h x) (D.toBase ⟨0, h⟩ x)) (p : ℕ)
    (hp : p < r) (x : (D.obj ⟨p, hp⟩).points) (k : Fin (p + 1)) :
    P (vertexValues D c p hp x k) (D.toBase ⟨p, hp⟩ x) := by
  induction p with
  | zero => exact h hp x
  | succ p ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [vertexValues_last, ← D.toBase_face p hp 0]
      exact ih _ _ _
    | cast k =>
      rw [vertexValues_castSucc, ← D.toBase_face p hp (Fin.last _)]
      exact ih _ _ _

end Vertices

end FurtherTheory

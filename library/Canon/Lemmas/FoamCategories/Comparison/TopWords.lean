/-
Words from the top weight to itself are sums of shifts of its identity.
-/
import Canon.Lemmas.FoamCategories.GlHeight
import Canon.Lemmas.FoamCategories.Invariance.KilledWords

/-!
# Words at the top weight

At a weight that every `E_i` takes out of the `n`-bounded weights, every word is a finite sum of
shifts of the identity once those weights are killed: the rightmost `E` moves to the right
through the `F`s and dies there.

* `FoamCat.glHeight_wordAct_of_lowering`: a word of `F`s lowers the height of a weight.
* `FoamCat.exists_wordMultiplicity_of_top`: the multiplicities exist.
* `FoamCat.exists_hasMultiplicity_of_top`: every object of the killed hom category at a top weight
  is a sum of shifts of the identity.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable {m : ℕ}

/-- A letter changes the height by its sign. -/
theorem glHeight_act (l : Letter (Fin (m - 1))) (lam : Fin m → ℤ) :
    glHeight m (act (glRoot m) l lam) = glHeight m lam + (l.1 : ℤ) := by
  rw [act, map_add, map_zsmul, glHeight_root, smul_eq_mul, mul_one]

/-- A word of `F`s lowers the height by its length. -/
theorem glHeight_wordAct_of_lowering (v : List (Letter (Fin (m - 1))))
    (hv : ∀ l ∈ v, l.1 = -1) (lam : Fin m → ℤ) :
    glHeight m (wordAct (act (glRoot m)) v lam) = glHeight m lam - v.length := by
  induction v with
  | nil => simp
  | cons l v ih =>
    rw [wordAct_cons, glHeight_act, ih fun x hx => hv x (List.mem_cons_of_mem _ hx),
      hv l (List.mem_cons_self ..)]
    simp
    ring

variable {k : Type u} [Field k] {n : ℕ} {lam : Fin m → ℤ}

/-- **Words at a top weight are sums of shifts of the identity.** -/
theorem exists_wordMultiplicity_of_top (h0 : UnitSurvives k n lam)
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam))
    (w : List (Letter (Fin (m - 1)))) :
    letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
      (glQ_isWeightedHomogeneous k)
    ∃ P, WordMultiplicity (glKilledUnit k n lam) w P := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  let _ := completedLinear (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) lam lam
  have tri := isTriangular_killed (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) (lam := lam)
    {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
  suffices h : ∀ (d : ℕ) (w : List (Letter (Fin (m - 1)))), w.length = d →
      ∃ P, WordMultiplicity (glKilledUnit k n lam) w P from h _ w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    have key : ∀ (v u : List (Letter (Fin (m - 1)))) (i : Fin (m - 1)), (∀ l ∈ v, l.1 = -1) →
        (u ++ (1, i) :: v).length = d →
        ∃ P, WordMultiplicity (glKilledUnit k n lam) (u ++ (1, i) :: v) P := by
      intro v
      induction v with
      | nil =>
        intro u i _ _
        refine ⟨0, fun hu s => ?_⟩
        rw [mul_zero]
        refine HasMultiplicity.of_id_eq_zero (id_objectQuotient_eq_zero
          ⟨_, s, ⟨u, [(1, i)], rfl, ?_⟩, rfl⟩)
        simpa [wordAct_cons] using htop i
      | cons l v ihv =>
        obtain ⟨e, j⟩ := l
        intro u i hv hlen
        obtain rfl : e = -1 := hv _ (List.mem_cons_self ..)
        obtain ⟨P, hP⟩ := ihv (u ++ [(-1, j)]) i (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          (by simp at hlen ⊢; omega)
        have hP' : WordMultiplicity (glKilledUnit k n lam) (u ++ (-1, j) :: (1, i) :: v) P := by
          simpa using hP
        rcases eq_or_ne i j with rfl | hij
        · obtain ⟨R, hR⟩ := ihd (u ++ v).length (by simp at hlen ⊢; omega) (u ++ v) rfl
          exact ⟨_, WordMultiplicity.exchange (glKilledUnit k n lam) tri h0 1 i u v hP' hR⟩
        · exact ⟨P, WordMultiplicity.commute (glKilledUnit k n lam) hij 1 u v hP'⟩
    intro w hd
    by_cases hw : ∀ l ∈ w, l.1 = -1
    · by_cases hl : wordAct (act (glRoot m)) w lam = lam
      · have := glHeight_wordAct_of_lowering w hw lam
        rw [hl] at this
        obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨1, WordMultiplicity.nil _⟩
      · exact ⟨0, fun h => absurd h hl⟩
    · push Not at hw
      obtain ⟨u, i, v, rfl, hv⟩ : ∃ u i v, w = u ++ (1, i) :: v ∧ ∀ l ∈ v, l.1 = -1 := by
        clear hd
        induction w with
        | nil => simp at hw
        | cons l w ih =>
          by_cases hw' : ∀ x ∈ w, x.1 = -1
          · obtain ⟨e, i⟩ := l
            obtain ⟨x, hx, hne⟩ := hw
            rcases List.mem_cons.1 hx with rfl | hx
            · obtain rfl : e = 1 := (Int.units_eq_one_or e).resolve_right hne
              exact ⟨[], i, w, rfl, hw'⟩
            · exact absurd (hw' x hx) hne
          · push Not at hw'
            obtain ⟨u, i, v, rfl, hv⟩ := ih hw'
            exact ⟨l :: u, i, v, rfl, hv⟩
      exact key v u i hv hd

/-- A functor carries a retract of a sum of objects with multiplicities to such an object. -/
theorem HasMultiplicity.exists_of_isSumRetract {E : Type*} [Category E] [Preadditive E]
    {D : Type*} [Category D] [Preadditive D] [Linear k D] {Y : ℤ → D} (h : IsTriangular k Y)
    (G : E ⥤ D) [G.Additive] {ι : Type*} {X : ι → E} {P : E} (hP : IsSumRetract X P)
    (hX : ∀ a, ∃ Q, HasMultiplicity Y (G.obj (X a)) Q) :
    ∃ Q, HasMultiplicity Y (G.obj P) Q := by
  classical
  obtain ⟨τ, _, σ, a, b, hab⟩ := hP
  choose Q M fM dM d hD hQ using fun t => hX (σ t)
  have hsum : ∑ j : Σ t, M t, (G.map (a j.1) ≫ (hD j.1).some.proj j.2) ≫
      (hD j.1).some.incl j.2 ≫ G.map (b j.1) = 𝟙 (G.obj P) := by
    rw [Fintype.sum_sigma, ← G.map_id, ← hab, G.map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc ((hD t).some.proj _) ((hD t).some.incl _),
      ← Preadditive.sum_comp, (hD t).some.sum_proj_incl, Category.id_comp, G.map_comp]
  obtain ⟨S, -, D', -, -⟩ := h.exists_decomposition (fun j : Σ t, M t => d j.1 j.2) Finset.univ
    (𝟙 (G.obj P)) (Category.id_comp _) _ _ hsum (fun _ _ => Category.comp_id _)
    (fun _ _ => Category.id_comp _)
  exact ⟨∑ j : S, LaurentPolynomial.T (d j.1.1 j.1.2), S, inferInstance, inferInstance,
    fun j => d j.1.1 j.1.2,
    ⟨{ incl := fun j => D'.incl j
       proj := fun j => D'.proj j
       incl_proj_self := fun j _ => D'.incl_proj_self j j.2
       incl_proj_of_ne := fun j _ j' _ hne =>
        D'.incl_proj_of_ne j j.2 j' j'.2 fun e => hne (Subtype.ext e)
       sum_proj_incl :=
        (Finset.sum_coe_sort S fun j => D'.proj j ≫ D'.incl j).trans D'.sum_proj_incl }⟩, rfl⟩

/-- **At a top weight every object without unbounded weights is a sum of shifts of the
identity.** -/
theorem exists_hasMultiplicity_of_top (h0 : UnitSurvives k n lam)
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam))
    (P : GlCompletedHom (k := k) lam lam) :
    ∃ Q, HasMultiplicity (fun s : ℤ => killedWord (k := k) n [] lam lam rfl s)
      ((toKilled (k := k) n lam lam).obj P) Q := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  refine HasMultiplicity.exists_of_isSumRetract (isTriangular_killedUnit lam)
    (toKilled (k := k) n lam lam)
    (Shifted.isSumRetract_shiftObj P) fun x => ?_
  obtain ⟨⟨w, hw⟩, s⟩ := x
  obtain ⟨Q, hQ⟩ := exists_wordMultiplicity_of_top h0 htop w
  exact ⟨_, hQ hw s⟩

end FoamCat

end

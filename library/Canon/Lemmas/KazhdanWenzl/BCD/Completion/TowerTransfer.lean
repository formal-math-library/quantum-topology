import Canon.Lemmas.KazhdanWenzl.BCD.TowerKernel

/-!
# Towers carried along isomorphisms of their levels

* `TubaWenzl.Tower.mapEquiv`: a tower carried along algebra isomorphisms of its levels.
* `TubaWenzl.Tower.IsNondegenerate.mapEquiv`, `TubaWenzl.Tower.genHom_mapEquiv_surjective`: it is
  nondegenerate, and reached by its generators, when the given tower is.
-/

namespace TubaWenzl.Tower

universe u v v'

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] {A' : ℕ → Type v'} [∀ n, Ring (A' n)] [∀ n, Algebra k (A' n)]
  (T : Tower P A) (Φ : ∀ n, A n ≃ₐ[k] A' n)

/-- The tower carried along algebra isomorphisms of its levels. -/
def mapEquiv : Tower P A' where
  incl n := ((Φ (n + 1)).toAlgHom.comp (T.incl n)).comp (Φ n).symm.toAlgHom
  g n := Units.map (Φ (n + 2)).toAlgHom.toRingHom.toMonoidHom (T.g n)
  e n := Φ (n + 2) (T.e n)
  cond n := ((Φ n).toLinearMap.comp (T.cond n)).comp (Φ (n + 1)).symm.toLinearMap
  skein n := by
    have h := congrArg (Φ (n + 2)) (T.skein n)
    simpa using h
  e_mul_e n := by rw [← map_mul, T.e_mul_e, map_smul]
  g_mul_e n := by
    have h := congrArg (Φ (n + 2)) (T.g_mul_e n)
    simpa using h
  e_mul_g n := by
    have h := congrArg (Φ (n + 2)) (T.e_mul_g n)
    simpa using h
  commute_g n a := by
    simpa using (T.commute_g n ((Φ n).symm a)).map (Φ (n + 2))
  commute_e n a := by
    simpa using (T.commute_e n ((Φ n).symm a)).map (Φ (n + 2))
  braid n := by simpa using congrArg (Φ (n + 3)) (T.braid n)
  e_g_e n := by simpa using congrArg (Φ (n + 3)) (T.e_g_e n)
  e_g_e' n := by simpa using congrArg (Φ (n + 3)) (T.e_g_e' n)
  e_e_e n := by simpa using congrArg (Φ (n + 3)) (T.e_e_e n)
  e_e_e' n := by simpa using congrArg (Φ (n + 3)) (T.e_e_e' n)
  g_g_e n := by simpa using congrArg (Φ (n + 3)) (T.g_g_e n)
  g_g_e' n := by simpa using congrArg (Φ (n + 3)) (T.g_g_e' n)
  e_g_g n := by simpa using congrArg (Φ (n + 3)) (T.e_g_g n)
  e_g_g' n := by simpa using congrArg (Φ (n + 3)) (T.e_g_g' n)
  cond_incl n a := by simp [T.cond_incl]
  cond_mul_left n a x := by simp [T.cond_mul_left]
  cond_mul_right n x a := by simp [T.cond_mul_right]
  cond_g n := by simp [T.cond_g]
  cond_e n := by simp [T.cond_e]
  e_mul_mul_e n x := by
    simpa using congrArg (Φ (n + 2)) (T.e_mul_mul_e n ((Φ (n + 1)).symm x))
  cond_conj n x := by
    simp [T.cond_conj]

/-- The inclusions of the carried tower are those of the given one, carried along. -/
@[simp] theorem mapEquiv_incl (n : ℕ) (a : A n) :
    (T.mapEquiv Φ).incl n (Φ n a) = Φ (n + 1) (T.incl n a) := by
  simp [mapEquiv]

/-- The trace of the carried tower. -/
theorem trace_mapEquiv : ∀ (n : ℕ) (a : A n),
    (T.mapEquiv Φ).trace n (Φ n a) = Φ 0 (T.trace n a)
  | 0, _ => rfl
  | n + 1, a => by
    change (T.mapEquiv Φ).trace n ((T.mapEquiv Φ).cond n _) = Φ 0 (T.trace n (T.cond n a))
    rw [← trace_mapEquiv n]
    simp [mapEquiv]

/-- The carried tower is nondegenerate when the given one is. -/
theorem IsNondegenerate.mapEquiv (h : T.IsNondegenerate) :
    (T.mapEquiv Φ).IsNondegenerate := by
  refine ⟨?_, fun n a b => ?_, fun n a ha => ?_⟩
  · have : ⇑(algebraMap k (A' 0)) = Φ 0 ∘ algebraMap k (A 0) :=
      funext fun c => ((Φ 0).commutes c).symm
    rw [this]
    exact (Φ 0).bijective.comp h.1
  · obtain ⟨a, rfl⟩ := (Φ n).surjective a
    obtain ⟨b, rfl⟩ := (Φ n).surjective b
    rw [← map_mul, ← map_mul, trace_mapEquiv, trace_mapEquiv, h.2.1]
  · obtain ⟨a, rfl⟩ := (Φ n).surjective a
    rw [h.2.2 n a fun b => (Φ 0).injective ?_, map_zero]
    rw [← trace_mapEquiv, map_mul, ha, map_zero]

/-- The crossings and cups over caps of the carried tower are the images of those given. -/
theorem gAt_eAt_mapEquiv {n : ℕ} : ∀ {i : ℕ}, i + 2 ≤ n →
    ((T.mapEquiv Φ).gAt n i : A' n) = Φ n (T.gAt n i) ∧
      (T.mapEquiv Φ).eAt n i = Φ n (T.eAt n i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    by_cases h : i + 1 = n
    · subst h
      rw [gAt_last, gAt_last, eAt_last, eAt_last]
      exact ⟨rfl, rfl⟩
    · obtain ⟨h₁, h₂⟩ := ih (i := i) (by omega)
      rw [(T.mapEquiv Φ).coe_gAt_succ (by omega), T.coe_gAt_succ (by omega),
        (T.mapEquiv Φ).eAt_succ (by omega), T.eAt_succ (by omega), h₁, h₂]
      exact ⟨mapEquiv_incl T Φ _ _, mapEquiv_incl T Φ _ _⟩

/-- The carried tower is reached by its generators when the given one is. -/
theorem genHom_mapEquiv_surjective (h : ∀ n, Function.Surjective (T.genHom n)) (n : ℕ) :
    Function.Surjective ((T.mapEquiv Φ).genHom n) := by
  have key : (T.mapEquiv Φ).genHom n = (Φ n).toAlgHom.comp (T.genHom n) :=
    BWMAlgebra.algHom_ext
      (fun i => by
        rw [AlgHom.comp_apply, genHom_g, genHom_g]
        exact (gAt_eAt_mapEquiv T Φ (by omega)).1)
      (fun i => by
        rw [AlgHom.comp_apply, genHom_e, genHom_e]
        exact (gAt_eAt_mapEquiv T Φ (by omega)).2)
  rw [key]
  exact (Φ n).surjective.comp (h n)

end TubaWenzl.Tower

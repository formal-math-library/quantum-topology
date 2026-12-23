/-
Simple curves of normal loops from disjoint chords.
-/
import Canon.Lemmas.KnotResurgence.SimpleLoops

/-!
# Joined chords

Chords of the steps of a normal loop whose ends are joined by the gluings form a closed curve.  It
has no self-intersections when no two of the chords meet inside one triangle.

## Main results

* `SpineCalculus.Peripheral.mk_chordPoint_one`: consecutive chords with matched fractions are
  joined.
* `TuraevViro.GluedTetrahedra.CuspLoop.exists_injOn_of_chords`: joined chords that do not meet are
  a simple curve.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set
open scoped unitInterval

namespace SpineCalculus.Peripheral

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A point of a side is glued to the corresponding point of the neighbouring side. -/
theorem mk_neighbour {t t' : T.Tet} {c : Fin 4} (v : TuraevViro.truncatedTetrahedron (T.ideal t))
    (hv : v.1 c = 0) (ht : (T.neighbourSide t c).1 = t')
    (w : TuraevViro.truncatedTetrahedron (T.ideal t')) (hw : w.1 = v.1 ∘ (T.gluingPerm t c).symm) :
    Quot.mk (GlueStep T.side T.perm T.ideal) ⟨t, v⟩ = Quot.mk _ ⟨t', w⟩ := by
  obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, c)
  obtain ⟨rfl, rfl⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = c := by simp [hf]
  cases β
  · rw [T.neighbourSide_side_false] at ht
    rw [T.gluingPerm_side_false] at hw
    subst ht
    exact Quot.sound ⟨f, rfl, hv, rfl, hw⟩
  · rw [T.neighbourSide_side_true] at ht
    rw [T.gluingPerm_side_true] at hw
    subst ht
    refine (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm
    · simpa [hw, T.perm_apex] using hv
    · funext d
      simp [hw]

/-- The end of a chord, read through a gluing, is the start of the chord with the matched
fraction. -/
theorem chordPoint_zero_eq (π π' g : Equiv.Perm (Fin 4)) (h2 : π' 2 = g (π 3))
    (h0 : π' 0 = g (π 0)) {a b a' b' : Set.Ioo (0 : ℝ) 1}
    (h : (a' : ℝ) = if g (π 1) = π' 1 then (b : ℝ) else 1 - b) :
    chordPoint π' a' b' 0 = chordPoint π a b 1 ∘ g.symm := by
  have hq : ∀ q : Equiv.Perm (Fin 4), q 0 = 0 → q 3 = 2 →
      (q 1 = 1 ∧ q 2 = 3) ∨ (q 1 = 3 ∧ q 2 = 1) := by decide
  funext c
  obtain ⟨k, rfl⟩ := (π.trans g).surjective c
  have e : ∀ i, π'.symm (g (π i)) = ((π.trans g).trans π'.symm) i := fun _ => rfl
  have h1 : g (π 1) = π' 1 ↔ π'.symm (g (π 1)) = 1 := (Equiv.symm_apply_eq π').symm
  simp only [chordPoint, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  have e0 : π'.symm (g (π 0)) = 0 := by simp [← h0]
  have e3 : π'.symm (g (π 3)) = 2 := by simp [← h2]
  rcases hq ((π.trans g).trans π'.symm) (by simp [← h0]) (by simp [← h2]) with ⟨s1, s2⟩ | ⟨s1, s2⟩
  all_goals
    rw [← e] at s1 s2
    simp only [h1, s1] at h
    fin_cases k <;> simp_all

/-- **Chords with matched fractions are joined**: where one ends the next begins. -/
theorem mk_chordPoint_one (L : T.CuspLoop) (i : Fin (L.n + 1)) {a b a' b' : Set.Ioo (0 : ℝ) 1}
    (h : (a' : ℝ) = if T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) =
      (L.step (i + 1)).2 1 then (b : ℝ) else 1 - b) :
    Quot.mk (GlueStep T.side T.perm T.ideal)
        ⟨(L.step i).1, ⟨chordPoint (L.step i).2 a b 1, chordPoint_mem _ _ _ _ _⟩⟩ =
      Quot.mk _ ⟨(L.step (i + 1)).1,
        ⟨chordPoint (L.step (i + 1)).2 a' b' 0, chordPoint_mem _ _ _ _ _⟩⟩ :=
  mk_neighbour (c := (L.step i).2 3) _ (by simp [chordPoint])
    (congrArg Prod.fst (L.tet_step_succ i)).symm _
    (chordPoint_zero_eq _ _ _ (L.gluingPerm_step_three i).symm (L.vertex_step_succ i) h)

end SpineCalculus.Peripheral

namespace TuraevViro.GluedTetrahedra.CuspLoop

open SpineCalculus.Peripheral

/-- Curves that are joined cyclically form a closed path through them in equal times. -/
theorem exists_path_of_joined {X : Type*} [TopologicalSpace X] {n : ℕ} (c : Fin (n + 1) → C(I, X))
    (hc : ∀ i, c i 1 = c (i + 1) 0) : ∃ (x : X) (γ : Path x x), ∀ (i : Fin (n + 1)) (s : I),
      γ.extend (((i : ℕ) + (s : ℝ)) / (n + 1)) = c i s := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hfin : ∀ t : I, min ⌊(t : ℝ) * (n + 1)⌋₊ n < n + 1 := fun t => by omega
  let loc : Fin (n + 1) → I → X := fun i t =>
    c i (projIcc 0 1 zero_le_one ((t : ℝ) * (n + 1) - (i : ℕ)))
  let g : I → X := fun t => loc ⟨_, hfin t⟩ t
  have hg : ∀ (i : Fin (n + 1)) (t : I), (i : ℕ) ≤ (t : ℝ) * (n + 1) →
      (t : ℝ) * (n + 1) ≤ (i : ℕ) + 1 → g t = loc i t := by
    intro i t h1 h2
    obtain h2 | h2 := h2.lt_or_eq
    · have : min ⌊(t : ℝ) * (n + 1)⌋₊ n = (i : ℕ) := by
        rw [(Nat.floor_eq_iff (mul_nonneg t.2.1 hn.le)).2 ⟨h1, h2⟩]
        omega
      simp only [g, show (⟨_, hfin t⟩ : Fin (n + 1)) = i from Fin.ext this]
    · have hf : ⌊(t : ℝ) * (n + 1)⌋₊ = (i : ℕ) + 1 := by
        rw [h2]; exact_mod_cast Nat.floor_natCast _
      by_cases hi : (i : ℕ) = n
      · have : min ⌊(t : ℝ) * (n + 1)⌋₊ n = (i : ℕ) := by omega
        simp only [g, show (⟨_, hfin t⟩ : Fin (n + 1)) = i from Fin.ext this]
      · have hv : ((i + 1 : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (a := 1) (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have : (⟨_, hfin t⟩ : Fin (n + 1)) = i + 1 := Fin.ext (by rw [hv]; simp only; omega)
        rw [show g t = loc (i + 1) t from congrArg (fun j => loc j t) this]
        simp only [loc, h2, hv]
        push_cast
        rw [sub_self, add_sub_cancel_left, projIcc_left, projIcc_right]
        exact (hc i).symm
  have hcont : Continuous g := by
    refine (locallyFinite_of_finite fun i : Fin (n + 1) =>
      {t : I | ((i : ℕ) : ℝ) ≤ (t : ℝ) * (n + 1) ∧
        (t : ℝ) * (n + 1) ≤ (i : ℕ) + 1}).continuous ?_ (fun i => ?_) fun i => ?_
    · refine iUnion_eq_univ_iff.2 fun t => ⟨⟨_, hfin t⟩, ?_, ?_⟩
      · exact le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (mul_nonneg t.2.1 hn.le))
      · simp only [Nat.cast_min]
        rcases le_total (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) n with h | h
        · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
        · rw [min_eq_right h]; nlinarith [t.2.2]
    · have hl : Continuous fun t : I => (t : ℝ) * (n + 1) :=
        continuous_subtype_val.mul continuous_const
      exact (isClosed_le continuous_const hl).inter (isClosed_le hl continuous_const)
    · refine (Continuous.continuousOn ?_).congr fun t ht => hg i t ht.1 ht.2
      exact (c i).continuous.comp (continuous_projIcc.comp (by fun_prop))
  have h0 : g 0 = c 0 0 := by
    rw [hg 0 0 (by simp) (by simp)]
    simp [loc]
  have h1 : g 1 = c 0 0 := by
    rw [hg (Fin.last n) 1 (by simp) (by simp)]
    have : Fin.last n + 1 = 0 := Fin.ext (by simp)
    simpa [loc, this] using hc (Fin.last n)
  refine ⟨c 0 0, ⟨⟨g, hcont⟩, h0, h1⟩, fun i s => ?_⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast i.is_lt
  have hmem : ((i : ℕ) + (s : ℝ)) / (n + 1) ∈ I :=
    ⟨by have := s.2.1; positivity, by rw [div_le_one hn]; linarith [s.2.2]⟩
  rw [Path.extend_apply _ hmem]
  show g _ = c i s
  rw [hg i _ (by simp [hn.ne', s.2.1]) (by simp [hn.ne', s.2.2])]
  simp [loc, hn.ne']

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The parameter of a point of a chord is unique. -/
theorem chordPoint_injective (π : Equiv.Perm (Fin 4)) (a b : Ioo (0 : ℝ) 1) :
    Function.Injective (chordPoint π a b) := fun s s' h => by
  have := congrFun h (π 2)
  simp only [chordPoint, Function.comp_apply, Equiv.symm_apply_apply] at this
  refine Subtype.ext (mul_right_cancel₀ b.2.1.ne' ?_)
  simpa using this

/-- The point of the space at the parameter `s` of a chord of the step `i`. -/
def chordImage (L : T.CuspLoop) (a b : Fin (L.n + 1) → Ioo (0 : ℝ) 1) (i : Fin (L.n + 1)) (s : I) :
    M :=
  T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨chordPoint (L.step i).2 (a i) (b i) s,
    chordPoint_mem _ _ _ s _⟩⟩)

/-- A chord depends continuously on its parameter. -/
theorem continuous_chordImage (L : T.CuspLoop) (a b : Fin (L.n + 1) → Ioo (0 : ℝ) 1)
    (i : Fin (L.n + 1)) : Continuous (chordImage L a b i) := by
  have h : Continuous fun s : I => chordPoint (L.step i).2 (a i) (b i) s := by
    refine continuous_pi fun c => ?_
    simp only [chordPoint, Function.comp_apply]
    generalize (L.step i).2.symm c = j
    fin_cases j <;> simp <;> fun_prop
  exact T.homeo.continuous.comp
    (continuous_quot_mk.comp (continuous_sigmaMk.comp (h.subtype_mk _)))

/-- **Joined chords that do not meet are a simple curve.** -/
theorem exists_injOn_of_chords (L : T.CuspLoop) (a b : Fin (L.n + 1) → Ioo (0 : ℝ) 1)
    (hjoin : ∀ i, (a (i + 1) : ℝ) =
      if T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1
        then (b i : ℝ) else 1 - b i)
    (hdisj : ∀ i j s s', (L.step i).1 = (L.step j).1 →
      chordPoint (L.step i).2 (a i) (b i) s = chordPoint (L.step j).2 (a j) (b j) s' → i = j) :
    ∃ (x : M) (γ : Path x x), InjOn γ {s | (s : ℝ) < 1} ∧
      ∀ i s, γ (time i s) = chordImage L a b i s := by
  obtain ⟨x, γ, hγ⟩ := exists_path_of_joined
    (fun i => ⟨chordImage L a b i, continuous_chordImage L a b i⟩) fun i =>
      congrArg T.homeo (mk_chordPoint_one L i (hjoin i))
  have hγ' : ∀ i s, γ (time i s) = chordImage L a b i s := fun i s =>
    (Path.extend_apply γ (time i s).2).symm.trans (hγ i s)
  refine ⟨x, γ, fun t ht t' ht' e => ?_, hγ'⟩
  obtain ⟨i, s, hs, rfl⟩ := exists_time L ht
  obtain ⟨j, s', hs', rfl⟩ := exists_time L ht'
  rw [hγ', hγ'] at e
  have e := T.homeo.injective e
  have hsame : (L.step j).1 = (L.step i).1 →
      chordPoint (L.step j).2 (a j) (b j) s' = chordPoint (L.step i).2 (a i) (b i) s →
        time i s = time j s' := by
    intro e1 e2
    obtain rfl := hdisj _ _ _ _ e1 e2
    rw [chordPoint_injective _ _ _ e2]
  by_cases h0 : (s : ℝ) = 0
  · rcases eq_or_eq_neighbour_of_mk_eq (c := (L.step i).2 2)
      (fun d hd => (((chordPoint_apply _ _ _ s d).2 hs).1 hd).1) e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hsame e1 e2
    · exfalso
      dsimp only at e1 e2
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp⟩
      obtain rfl : s = 0 := Subtype.ext h0
      have hn := L.tet_step_succ k
      have hg : T.gluingPerm (L.step (k + 1)).1 ((L.step (k + 1)).2 2) =
          (T.gluingPerm (L.step k).1 ((L.step k).2 3)).symm :=
        (congrArg (fun p : T.Tet × Fin 4 => T.gluingPerm p.1 p.2) hn).trans
          (T.gluingPerm_neighbourSide _ _)
      have ht : (T.neighbourSide (L.step (k + 1)).1 ((L.step (k + 1)).2 2)) =
          ((L.step k).1, (L.step k).2 3) :=
        (congrArg (fun p : T.Tet × Fin 4 => T.neighbourSide p.1 p.2) hn).trans
          (T.neighbourSide_neighbourSide _ _)
      rw [ht] at e1
      rw [hg, Equiv.symm_symm, chordPoint_zero_eq _ _ _ (L.gluingPerm_step_three k).symm
        (L.vertex_step_succ k) (hjoin k), Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id] at e2
      obtain rfl := hdisj _ _ _ _ e1 e2
      rw [chordPoint_injective _ _ _ e2] at hs'
      exact absurd hs' (by simp)
  · have hp : ∀ d, chordPoint (L.step i).2 (a i) (b i) s d ≠ 0 := fun d hd =>
      h0 (((chordPoint_apply _ _ _ s d).2 hs).1 hd).2
    have e' := (QuotInvariant.mk_eq_mk_iff_of_isolated
      (fun _ ⟨_, _, h2, _, _⟩ => hp _ h2) (fun r ⟨f, _, h2, _, h4⟩ => hp (T.side (f, true)).2 (by
        have := congrFun h4 (T.side (f, true)).2
        dsimp only at this
        rw [this, ← T.perm_apex f]
        simpa using h2))).1 e
    exact hsame (congrArg Sigma.fst e').symm
      (congrArg (fun p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t) =>
        (p.2 : Fin 4 → ℝ)) e').symm

/-- So the loop has a simple realisation. -/
theorem exists_isSimpleRealization_of_chords (L : T.CuspLoop)
    (a b : Fin (L.n + 1) → Ioo (0 : ℝ) 1)
    (hjoin : ∀ i, (a (i + 1) : ℝ) =
      if T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1
        then (b i : ℝ) else 1 - b i)
    (hdisj : ∀ i j s s', (L.step i).1 = (L.step j).1 →
      chordPoint (L.step i).2 (a i) (b i) s = chordPoint (L.step j).2 (a j) (b j) s' → i = j) :
    ∃ (x : M) (γ : Path x x), L.IsSimpleRealization γ :=
  let ⟨x, γ, hinj, hγ⟩ := exists_injOn_of_chords L a b hjoin hdisj
  ⟨x, γ, hinj, a, b, fun i s => (Path.extend_apply γ (time i s).2).trans (hγ i s)⟩

end TuraevViro.GluedTetrahedra.CuspLoop

end

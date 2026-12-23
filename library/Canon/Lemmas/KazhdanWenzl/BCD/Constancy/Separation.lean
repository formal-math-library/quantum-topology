/-
Elements of the algebra of a family of parameters that isolate a vertex in every model.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.WalkFamily

/-!
# Isolating a vertex uniformly in the parameter

For a vertex and one model of a family of walk rules there is an element of the algebra of the
family at the degree of the vertex whose value in the given model is not zero and whose value in
every model at every point factors through the idempotent of the vertex. It is found by
induction on the degree: one level up the parts of the lower neighbours are removed by the
elements found before, the parts of the other upper neighbours by the Jucys–Murphy element.

* `TubaWenzl.WalkFamily.Isolates`: values that factor through the idempotent of a vertex.
* `TubaWenzl.WalkFamily.exists_isolates`: the elements.
-/

namespace TubaWenzl.WalkFamily

universe u v v' w

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]
  {G : Type w} [TopologicalSpace G] {F : ParamFamily k G} (W : WalkFamily F)

/-- The values of `x` in all models factor through the idempotent of the vertex `b`. -/
def Isolates (n : ℕ) (b : W.V) (x : F.BWM n) : Prop :=
  ∀ (t : G) (M : W.Model.{u, v} t), ∃ X Y, M.eval x = X * M.unit n b * Y

/-- The values of `z` in all models split into eigenvector parts through the vertices in `s`,
seen from the vertex `a` one level below. -/
def Splits (n : ℕ) (a : W.V) (s : Finset W.V) (z : F.BWM (n + 1)) : Prop :=
  ∀ (t : G) (M : W.Model.{u, v} t), ∃ X Y, M.corners.IsSplit (n + 1) (M.tower.jm n)
    ((W.rule t).val (W.vertex t a)) (s.map (W.vertex t).toEmbedding) X Y (M.eval z)

variable {W}

/-- The values of `z` in one model split into parts none of which is zero. -/
def SplitsAt {t : G} (M : W.Model.{u, v} t) (n : ℕ) (a : W.V) (s : Finset W.V)
    (z : F.BWM (n + 1)) : Prop :=
  ∃ X Y, M.corners.IsSplit (n + 1) (M.tower.jm n) ((W.rule t).val (W.vertex t a))
    (s.map (W.vertex t).toEmbedding) X Y (M.eval z) ∧
      ∀ b ∈ s, X (W.vertex t b) * M.unit (n + 1) b * Y (W.vertex t b) ≠ 0

/-- A vertex isolated one level below gives a splitting into its neighbours. -/
theorem Isolates.splits {n : ℕ} {a : W.V} {x : F.BWM n} (ha : W.AtLevel n a)
    (hx : Isolates.{u, v} W n a x) :
    Splits.{u, v} W n a (W.nbr a) (BWMAlgebra.ι x) := by
  intro t M
  obtain ⟨X, Y, h⟩ := hx t M
  obtain ⟨X', Y', hs, -⟩ := M.corners.exists_isSplit M.generated (ha.vertex t) X Y
  refine ⟨X', Y', ?_⟩
  rw [W.map_nbr, Model.eval, F.evalTower_incl, show F.evalTower M.tower n x = _ from h]
  exact hs

/-- A vertex isolated one level below gives in a model where it is not zero a splitting without
zero parts. -/
theorem Isolates.splitsAt {n : ℕ} {a : W.V} {x : F.BWM n} (ha : W.AtLevel n a)
    (hx : Isolates.{u, v} W n a x) {t : G} (M : W.Model.{u, v} t) (hne : M.eval x ≠ 0) :
    SplitsAt M n a (W.nbr a) (BWMAlgebra.ι x) := by
  obtain ⟨X, Y, h⟩ := hx t M
  obtain ⟨X', Y', hs, hne'⟩ := M.corners.exists_isSplit M.generated (ha.vertex t) X Y
  refine ⟨X', Y', ?_, fun b hb => hne' ?_ _ ((W.map_nbr t a) ▸ Finset.mem_map_of_mem _ hb)⟩
  · rw [W.map_nbr, Model.eval, F.evalTower_incl, show F.evalTower M.tower n x = _ from h]
    exact hs
  · rw [h] at hne
    exact (M.corners.exists_inverse M.isNondegenerate (ha.vertex t) hne).1

/-- The Jucys–Murphy element minus the eigenvalue of `c` removes `c`. -/
theorem Splits.erase_of_jm [DecidableEq W.V] {n : ℕ} {a c : W.V} (hc : c ∈ W.nbr a)
    {s : Finset W.V} {z : F.BWM (n + 1)} (hz : Splits.{u, v} W n a s z) :
    Splits.{u, v} W n a (s.erase c) (F.jmElt n * z -
      (⟨_, W.continuous_val a c hc⟩ : C(G, k)) • z) := by
  intro t M
  classical
  obtain ⟨X, Y, h⟩ := hz t M
  refine ⟨fun b => ((W.rule t).val (W.vertex t a) b -
    (W.rule t).val (W.vertex t a) (W.vertex t c)) • X b, Y, ?_⟩
  rw [Finset.map_erase, Model.eval, map_sub, map_mul, F.evalTower_jmElt, F.evalTower_smul]
  exact h.erase_of_jm (W.vertex t c)

/-- A sandwich of an element that isolates `c` removes `c`. -/
theorem Splits.erase_of_sandwich [DecidableEq W.V] {n : ℕ} {a c : W.V} {s : Finset W.V}
    (hc : c ∈ s) {z x H H' w : F.BWM (n + 1)} {α β : C(G, k)}
    (hz : Splits.{u, v} W n a s z) (hx : Isolates.{u, v} W (n + 1) c x)
    (hα : ParamFamily.HasTrace.{u, v} F (n + 1)
      (z * w * (z * H * x * H' * z) * w) α)
    (hβ : ParamFamily.HasTrace.{u, v} F (n + 1)
      ((z * H * x * H' * z) * w * (z * H * x * H' * z) * w) β) :
    Splits.{u, v} W n a (s.erase c) (α • (z * H * x * H' * z) - β • z) := by
  intro t M
  classical
  obtain ⟨X, Y, h⟩ := hz t M
  obtain ⟨X₁, Y₁, hX⟩ := hx t M
  have hc' : W.vertex t c ∈ s.map (W.vertex t).toEmbedding := Finset.mem_map_of_mem _ hc
  obtain ⟨l, hl, -⟩ := h.exists_sandwich hc' X₁ Y₁ (M.eval H) (M.eval H')
  have hp : M.eval (z * H * x * H' * z) = l • (X (W.vertex t c) *
      M.corners.unit (n + 1) (W.vertex t c) * Y (W.vertex t c)) := by
    rw [← hl, show M.corners.unit (n + 1) (W.vertex t c) = M.unit (n + 1) c from rfl, ← hX]
    simp only [Model.eval, map_mul]
  have h1 := M.tau_eval hα
  have h2 := M.tau_eval hβ
  refine ⟨fun b => (-(β t)) • X b, Y, ?_⟩
  rw [Finset.map_erase, Model.eval, map_sub, F.evalTower_smul, F.evalTower_smul]
  have := h.erase_of_sandwich hc' hp (w := M.eval w) (M.tau (n + 1))
  simp only [Model.eval, map_mul] at this h1 h2
  simp only [map_mul]
  rwa [h1, h2] at this

/-- Through a cup over a cap a vertex is isolated two levels up. -/
theorem Isolates.back {n : ℕ} {c : W.V} {x : F.BWM n} (hc : W.AtLevel n c)
    (hx : Isolates.{u, v} W n c x) :
    Isolates.{u, v} W (n + 2) c
      (BWMAlgebra.ι (BWMAlgebra.ι x) * BWMAlgebra.eLast F.rC F.dC (-F.etaC) n) := by
  intro t M
  obtain ⟨X, Y, h⟩ := hx t M
  obtain ⟨X', Y', h'⟩ := M.corners.exists_back_part (hc.vertex t) X Y
  refine ⟨X', Y', ?_⟩
  rw [Model.eval, map_mul, F.evalTower_incl, F.evalTower_incl, F.evalTower_eLast,
    show F.evalTower M.tower n x = _ from h]
  exact h'

variable {t₀ : G} (M₀ : W.Model.{u, v} t₀)

/-- Sandwiches remove any set of lower neighbours while no part in the given model vanishes. -/
theorem exists_splits_sdiff [DecidableEq W.V] {n : ℕ} {a : W.V} {z₀ : F.BWM (n + 1)}
    (h₁ : Splits.{u, v} W n a (W.nbr a) z₀) (h₂ : Splits.{u, v'} W n a (W.nbr a) z₀)
    (h₀ : SplitsAt M₀ n a (W.nbr a) z₀) (D : Finset W.V) (hD : D ⊆ W.nbr a)
    (hx : ∀ c ∈ D, ∃ x : F.BWM (n + 1), Isolates.{u, v} W (n + 1) c x ∧
      Isolates.{u, v'} W (n + 1) c x ∧ M₀.eval x ≠ 0) :
    ∃ z, Splits.{u, v} W n a (W.nbr a \ D) z ∧ Splits.{u, v'} W n a (W.nbr a \ D) z ∧
      SplitsAt M₀ n a (W.nbr a \ D) z := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty]; exact ⟨z₀, h₁, h₂, h₀⟩
  | @insert c D hcD ih =>
    classical
    obtain ⟨z, hz₁, hz₂, X, Y, hs, hne⟩ := ih (fun b hb => hD (Finset.mem_insert_of_mem hb))
      fun b hb => hx b (Finset.mem_insert_of_mem hb)
    obtain ⟨x, hx₁, hx₂, hxne⟩ := hx c (Finset.mem_insert_self _ _)
    have hc : c ∈ W.nbr a \ D := Finset.mem_sdiff.2 ⟨hD (Finset.mem_insert_self _ _), hcD⟩
    have hc' : W.vertex t₀ c ∈ (W.nbr a \ D).map (W.vertex t₀).toEmbedding :=
      Finset.mem_map_of_mem _ hc
    have hl := hs.atLevel _ hc'
    obtain ⟨X₁, Y₁, hX⟩ := hx₁ t₀ M₀
    rw [hX] at hxne
    obtain ⟨⟨w₁, hw₁⟩, hτ⟩ := M₀.corners.exists_inverse M₀.isNondegenerate hl (hne c hc)
    obtain ⟨⟨w₂, hw₂⟩, -⟩ := M₀.corners.exists_inverse M₀.isNondegenerate hl hxne
    set U := M₀.corners.unit (n + 1) (W.vertex t₀ c)
    have hUU : U * U = U := M₀.corners.mul_self hl
    obtain ⟨H, hH⟩ := M₀.eval_surjective (n + 1) (w₁ * X (W.vertex t₀ c) * U * Y₁ * w₂)
    obtain ⟨H', hH'⟩ := M₀.eval_surjective (n + 1) (w₂ * X₁ * U * Y (W.vertex t₀ c) * w₁)
    obtain ⟨w, hw⟩ := M₀.eval_surjective (n + 1) w₁
    obtain ⟨α, hα, hα'⟩ := ParamFamily.exists_hasTrace.{u, v, v'} F (n + 1)
      (z * w * (z * H * x * H' * z) * w)
    obtain ⟨β, hβ, hβ'⟩ := ParamFamily.exists_hasTrace.{u, v, v'} F (n + 1)
      ((z * H * x * H' * z) * w * (z * H * x * H' * z) * w)
    rw [Finset.sdiff_insert]
    refine ⟨_, hz₁.erase_of_sandwich hc hx₁ hα hβ, hz₂.erase_of_sandwich hc hx₂ hα' hβ',
      ?_⟩
    obtain ⟨-, -, hlast⟩ := hs.exists_sandwich hc' X₁ Y₁ (M₀.eval H) (M₀.eval H')
    have e1 : U * (Y (W.vertex t₀ c) * M₀.eval H * X₁) * U = U := by
      rw [hH]
      calc U * (Y (W.vertex t₀ c) * (w₁ * X (W.vertex t₀ c) * U * Y₁ * w₂) * X₁) * U
          = (U * (Y (W.vertex t₀ c) * w₁ * X (W.vertex t₀ c)) * U) * (Y₁ * w₂ * X₁ * U) := by
            simp only [mul_assoc]
        _ = U * (Y₁ * w₂ * X₁) * U := by rw [hw₁]; simp only [mul_assoc]
        _ = U := hw₂
    have e2 : U * (Y₁ * M₀.eval H' * X (W.vertex t₀ c)) * U = U := by
      rw [hH']
      calc U * (Y₁ * (w₂ * X₁ * U * Y (W.vertex t₀ c) * w₁) * X (W.vertex t₀ c)) * U
          = (U * (Y₁ * w₂ * X₁) * U) * (Y (W.vertex t₀ c) * w₁ * X (W.vertex t₀ c) * U) := by
            simp only [mul_assoc]
        _ = U * (Y (W.vertex t₀ c) * w₁ * X (W.vertex t₀ c)) * U := by
            rw [hw₂]; simp only [mul_assoc]
        _ = U := hw₁
    have hp : M₀.eval (z * H * x * H' * z) =
        (1 : k) • (X (W.vertex t₀ c) * U * Y (W.vertex t₀ c)) := by
      rw [one_smul, ← hlast e1 e2,
        show X₁ * U * Y₁ = M₀.eval x from hX.symm]
      simp only [Model.eval, map_mul]
    have hf : M₀.tau (n + 1) (M₀.eval (z * H * x * H' * z) * w₁ *
        M₀.eval (z * H * x * H' * z) * w₁) ≠ 0 := by
      rw [hp, one_smul, Ne, Model.tau_eq_zero_iff]
      convert hτ using 2
      calc M₀.tower.trace (n + 1) (X (W.vertex t₀ c) * U * Y (W.vertex t₀ c) * w₁ *
              (X (W.vertex t₀ c) * U * Y (W.vertex t₀ c)) * w₁)
          = M₀.tower.trace (n + 1) (X (W.vertex t₀ c) *
              (U * (Y (W.vertex t₀ c) * w₁ * X (W.vertex t₀ c)) * U) *
              (Y (W.vertex t₀ c) * w₁)) := by simp only [mul_assoc]
        _ = M₀.tower.trace (n + 1) ((U * Y (W.vertex t₀ c) * w₁) *
              (X (W.vertex t₀ c) * U)) := by
            rw [hw₁, M₀.isNondegenerate.2.1 (n + 1) (U * Y (W.vertex t₀ c) * w₁)]
            conv_lhs => rw [← hUU]
            simp only [mul_assoc]
        _ = M₀.tower.trace (n + 1) (U * (Y (W.vertex t₀ c) * w₁ * X (W.vertex t₀ c)) * U) := by
            simp only [mul_assoc]
        _ = M₀.tower.trace (n + 1) U := by rw [hw₁]
    have hsplit := hs.erase_of_sandwich hc' hp (w := w₁) (M₀.tau (n + 1))
    refine ⟨fun b => (-(β t₀)) • X b, Y, ?_, fun b hb => ?_⟩
    · rw [Finset.map_erase, Model.eval, map_sub, F.evalTower_smul, F.evalTower_smul]
      have h1 := M₀.tau_eval hα
      have h2 := M₀.tau_eval hβ
      simp only [Model.eval, map_mul] at hsplit h1 h2 hw
      rw [hw] at h1 h2
      simp only [map_mul]
      rwa [h1, h2] at hsplit
    · simp only [smul_mul_assoc]
      refine smul_ne_zero (neg_ne_zero.2 ?_) (hne b (Finset.mem_of_mem_erase hb))
      have h2 := M₀.tau_eval hβ
      simp only [Model.eval, map_mul] at h2 hf hw
      rw [hw] at h2
      rwa [← h2]

/-- The Jucys–Murphy element removes any set of neighbours with eigenvalues different from those
of the others in the given model. -/
theorem exists_splits_of_val_ne [DecidableEq W.V] {n : ℕ} {a : W.V} {s₀ : Finset W.V}
    {z₀ : F.BWM (n + 1)} (h₁ : Splits.{u, v} W n a s₀ z₀) (h₂ : Splits.{u, v'} W n a s₀ z₀)
    (h₀ : SplitsAt M₀ n a s₀ z₀) (hs₀ : s₀ ⊆ W.nbr a) (D : Finset W.V) (hD : D ⊆ s₀)
    (hval : ∀ b ∈ s₀, ∀ c ∈ D, b ≠ c → (W.rule t₀).val (W.vertex t₀ a) (W.vertex t₀ b) ≠
      (W.rule t₀).val (W.vertex t₀ a) (W.vertex t₀ c)) :
    ∃ z, Splits.{u, v} W n a (s₀ \ D) z ∧ Splits.{u, v'} W n a (s₀ \ D) z ∧
      SplitsAt M₀ n a (s₀ \ D) z := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty]; exact ⟨z₀, h₁, h₂, h₀⟩
  | @insert c D hcD ih =>
    classical
    obtain ⟨z, hz₁, hz₂, X, Y, hs, hne⟩ := ih (fun b hb => hD (Finset.mem_insert_of_mem hb))
      fun b hb d hd => hval b hb d (Finset.mem_insert_of_mem hd)
    have hc : c ∈ W.nbr a := hs₀ (hD (Finset.mem_insert_self _ _))
    rw [Finset.sdiff_insert]
    refine ⟨_, hz₁.erase_of_jm hc, hz₂.erase_of_jm hc, fun b =>
      ((W.rule t₀).val (W.vertex t₀ a) b - (W.rule t₀).val (W.vertex t₀ a) (W.vertex t₀ c)) • X b,
      Y, ?_, fun b hb => ?_⟩
    · rw [Finset.map_erase, Model.eval, map_sub, map_mul, F.evalTower_jmElt, F.evalTower_smul]
      exact hs.erase_of_jm (W.vertex t₀ c)
    · obtain ⟨hbc, hb'⟩ := Finset.mem_erase.1 hb
      simp only [smul_mul_assoc]
      exact smul_ne_zero (sub_ne_zero.2 (hval b (Finset.mem_sdiff.1 hb').1 c
        (Finset.mem_insert_self _ _) hbc)) (hne b hb')

/-- For a vertex and a model some element isolates the vertex at its degree in all models and is
not zero in the given one. -/
theorem exists_isolates : ∀ (n : ℕ) (b : W.V), W.deg b = n →
    ∃ x : F.BWM n, Isolates.{u, v} W n b x ∧ Isolates.{u, v'} W n b x ∧ M₀.eval x ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    have : Nonempty G := ⟨t₀⟩
    classical
    obtain _ | n := n
    · have hr : ∀ t, W.vertex t b = (W.rule t).root := fun t =>
        (W.rule t).eq_root_of_deg (by rw [W.deg_eq, hb])
      refine ⟨1, fun t M => ⟨1, 1, ?_⟩, fun t M => ⟨1, 1, ?_⟩, ?_⟩
      · rw [Model.eval, map_one, Model.unit, hr, M.corners.unit_root, mul_one, mul_one]
      · rw [Model.eval, map_one, Model.unit, hr, M.corners.unit_root, mul_one, mul_one]
      · have h := M₀.corners.ne_zero (WalkRule.atLevel_root (Γ := W.rule t₀))
        rw [M₀.corners.unit_root] at h
        rwa [Model.eval, map_one]
    · have hroot : W.vertex t₀ b ≠ (W.rule t₀).root := fun h => by
        have := (W.deg_eq t₀ b).symm.trans (congrArg _ h)
        rw [(W.rule t₀).deg_root, hb] at this
        omega
      obtain ⟨a', ha', hdeg⟩ := (W.rule t₀).exists_lower hroot
      obtain ⟨a, rfl⟩ := (W.vertex t₀).surjective a'
      rw [W.deg_eq, W.deg_eq, hb] at hdeg
      have hab : b ∈ W.nbr a := (mem_nbr t₀).1 ((W.rule t₀).mem_nbr_symm ha')
      have hal : W.AtLevel n a := ⟨by omega, by omega⟩
      obtain ⟨xa, hxa₁, hxa₂, hxa⟩ := ih n (by omega) a (by omega)
      obtain ⟨z₁, hz₁, hz₁', hz₁₀⟩ := exists_splits_sdiff M₀ (hxa₁.splits hal)
        (hxa₂.splits hal) (hxa₁.splitsAt hal M₀ hxa)
        ((W.nbr a).filter fun c => W.deg c + 1 = n) (Finset.filter_subset _ _) fun c hc => by
          obtain ⟨-, hc⟩ := Finset.mem_filter.1 hc
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hcl : W.AtLevel m c := ⟨by omega, by omega⟩
          obtain ⟨x, hx₁, hx₂, hx⟩ := ih m (by omega) c (by omega)
          refine ⟨_, hx₁.back hcl, hx₂.back hcl, ?_⟩
          rw [Model.eval, map_mul, F.evalTower_incl, F.evalTower_incl, F.evalTower_eLast]
          exact Tower.incl_incl_mul_e_ne_zero M₀.isNondegenerate hx
      have hup : ∀ c ∈ W.nbr a \ (W.nbr a).filter fun c => W.deg c + 1 = n,
          W.deg c = n + 1 := fun c hc => by
        rw [Finset.mem_sdiff, Finset.mem_filter] at hc
        have h1 := deg_nbr hc.1
        have h2 : W.deg c + 1 ≠ n := fun h => hc.2 ⟨hc.1, h⟩
        omega
      set s := W.nbr a \ (W.nbr a).filter fun c => W.deg c + 1 = n
      obtain ⟨z, hz, hz', hz₀⟩ := exists_splits_of_val_ne M₀ hz₁ hz₁' hz₁₀ Finset.sdiff_subset
        (s.erase b) (Finset.erase_subset _ _) fun b' hb' c hc hne heq => by
          have hc' := Finset.mem_of_mem_erase hc
          refine hne ((W.vertex t₀).injective ((W.rule t₀).val_injOn ((mem_nbr t₀).2
            (Finset.mem_sdiff.1 hb').1) ((mem_nbr t₀).2 (Finset.mem_sdiff.1 hc').1) ?_ ?_ heq))
          · rw [W.deg_eq, W.deg_eq, hup b' hb']; omega
          · rw [W.deg_eq, W.deg_eq, hup c hc']; omega
      have hbs : b ∈ s := Finset.mem_sdiff.2 ⟨hab, fun h => by
        have := (Finset.mem_filter.1 h).2; omega⟩
      rw [show s \ s.erase b = {b} by rw [Finset.sdiff_erase hbs, Finset.sdiff_self]; simp]
        at hz hz' hz₀
      refine ⟨z, fun t M => ?_, fun t M => ?_, ?_⟩
      · obtain ⟨X, Y, h⟩ := hz t M
        exact ⟨_, _, h.eq_sum.trans (by rw [Finset.map_singleton, Finset.sum_singleton]; rfl)⟩
      · obtain ⟨X, Y, h⟩ := hz' t M
        exact ⟨_, _, h.eq_sum.trans (by rw [Finset.map_singleton, Finset.sum_singleton]; rfl)⟩
      · obtain ⟨X, Y, h, hne⟩ := hz₀
        rw [h.eq_sum, Finset.map_singleton, Finset.sum_singleton]
        exact hne b (Finset.mem_singleton_self b)

end TubaWenzl.WalkFamily

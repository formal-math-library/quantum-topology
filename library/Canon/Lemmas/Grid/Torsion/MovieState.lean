/-
The algebra of a level of a movie of surfaces for the torsion order: the invariant, its changes
under the steps of a movie and the maps it gives at the top.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The invariant of a level of a movie

A level has components `C`, clusters (the components of the surface below it), the one of the
knot at the bottom being `none` and the others `some i`, a variable `v`, an endomorphism `f t`
for every component and an endomorphism `A w` for every vector `w` of a space `W` of arcs whose
endpoints have parities `proj w` in the clusters other than `none`.

`Grid.MovieState v₀ fK v cl proj f A d k` says: there are maps `Φ` from the bottom module to the
level and `G` back, commuting with the variables, such that for every family `S` of arcs, one
for each cluster other than `none`, and every list `L` of components
`v₀ ^ d G A_S f_L Φ = v₀ ^ k (α_S [L] + β f_K)`, where `α_S` and `β` are polynomials in `v₀`,
the constant term of `α_S` is the determinant of the parities of `S`, and `[L]` says that exactly
one component of every cluster is not in `L`.

A birth, a death, a split, a merge within a cluster and a merge of two clusters preserve it; the
counter `d` goes up at deaths, the counter `k` at splits and merges within a cluster.  At a knot
with one cluster it gives maps whose composite is `v₀ ^ (k - d)` up to an injective map, after
multiplication by `v₀ ^ d`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Matrix Polynomial

namespace Grid

variable {H₀ H H' : Type*} [AddCommGroup H₀] [Module (ZMod 2) H₀] [AddCommGroup H]
  [Module (ZMod 2) H] [AddCommGroup H'] [Module (ZMod 2) H']
variable {C C' : Type*} {W W' : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup W']
  [Module (ZMod 2) W'] {q : ℕ}

/-- The product of the endomorphisms of a family of arcs. -/
def arcProd (A : W → Module.End (ZMod 2) H) (S : Fin q → W) : Module.End (ZMod 2) H :=
  (List.ofFn fun i => A (S i)).prod

/-- The product of the endomorphisms of a list of components. -/
def compProd (f : C → Module.End (ZMod 2) H) (L : List C) : Module.End (ZMod 2) H :=
  (L.map f).prod

/-- Exactly one component of every cluster is not in `L`. -/
def IsRooted (cl : C → Option (Fin q)) (L : List C) : Prop :=
  ∀ c, ∃! t, cl t = c ∧ t ∉ L

open Classical in
/-- `1` if exactly one component of every cluster is not in `L`, and `0` otherwise. -/
noncomputable def rootInd (R : Type*) [Semiring R] (cl : C → Option (Fin q)) (L : List C) : R :=
  if IsRooted cl L then 1 else 0

theorem rootInd_congr {R : Type*} [Semiring R] {D : Type*} {q' : ℕ} {cl : C → Option (Fin q)}
    {cl' : D → Option (Fin q')} {L : List C} {L' : List D}
    (h : IsRooted cl L ↔ IsRooted cl' L') : rootInd R cl L = rootInd R cl' L' := by
  classical
  unfold rootInd
  exact if_congr h rfl rfl

/-- The invariant of a level. -/
def MovieState (v₀ fK : Module.End (ZMod 2) H₀) (v : Module.End (ZMod 2) H)
    (cl : C → Option (Fin q)) (proj : W →ₗ[ZMod 2] (Fin q → ZMod 2))
    (f : C → Module.End (ZMod 2) H) (A : W → Module.End (ZMod 2) H) (d k : ℕ) : Prop :=
  ∃ (Φ : H₀ →ₗ[ZMod 2] H) (G : H →ₗ[ZMod 2] H₀) (α : (Fin q → W) → (ZMod 2)[X])
    (β : (Fin q → W) → List C → (ZMod 2)[X]),
    Φ ∘ₗ v₀ = v ∘ₗ Φ ∧ G ∘ₗ v = v₀ ∘ₗ G ∧
    (∀ S, (α S).coeff 0 = (Matrix.of fun i => proj (S i)).det) ∧
      ∀ S L, L.Nodup → v₀ ^ d * (G ∘ₗ (arcProd A S * compProd f L) ∘ₗ Φ) =
        v₀ ^ k * (aeval v₀ (α S * rootInd (ZMod 2)[X] cl L) + aeval v₀ (β S L) * fK)

omit [Module (ZMod 2) W] in
/-- A map that intertwines the factors intertwines the products. -/
theorem comp_listProd {ι : Type*} (a : H →ₗ[ZMod 2] H') (F : ι → Module.End (ZMod 2) H)
    (F' : ι → Module.End (ZMod 2) H') (l : List ι) (h : ∀ i ∈ l, a ∘ₗ F i = F' i ∘ₗ a) :
    a ∘ₗ (l.map F).prod = (l.map F').prod ∘ₗ a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h i List.mem_cons_self,
      LinearMap.comp_assoc, ih fun j hj => h j (List.mem_cons_of_mem i hj),
      LinearMap.comp_assoc]

/-- A map that intertwines two pairs of factors intertwines their products. -/
theorem comp_mul (a : H →ₗ[ZMod 2] H') {X Y : Module.End (ZMod 2) H}
    {X' Y' : Module.End (ZMod 2) H'} (hX : a ∘ₗ X = X' ∘ₗ a) (hY : a ∘ₗ Y = Y' ∘ₗ a) :
    a ∘ₗ (X * Y) = (X' * Y') ∘ₗ a := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hX,
    LinearMap.comp_assoc, hY, LinearMap.comp_assoc]

/-- A map that intertwines two endomorphisms intertwines their polynomials. -/
theorem comp_aeval (a : H →ₗ[ZMod 2] H') {v : Module.End (ZMod 2) H}
    {v' : Module.End (ZMod 2) H'} (h : a ∘ₗ v = v' ∘ₗ a) (p : (ZMod 2)[X]) :
    a ∘ₗ aeval v p = aeval v' p ∘ₗ a := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp [LinearMap.comp_add, LinearMap.add_comp, hp, hp']
  | monomial e c =>
    have hpow : a ∘ₗ (v ^ e) = (v' ^ e) ∘ₗ a := by
      induction e with
      | zero => rfl
      | succ e ih => rw [pow_succ, pow_succ]; exact comp_mul a ih h
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.comp_smul, LinearMap.smul_comp, hpow]

omit [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup W'] [Module (ZMod 2) W'] in
/-- An intertwiner of the arcs intertwines their products. -/
theorem comp_arcProd_eq (a : H →ₗ[ZMod 2] H') {A : W → Module.End (ZMod 2) H}
    {A' : W' → Module.End (ZMod 2) H'} (π : W' → W) (h : ∀ w, a ∘ₗ A (π w) = A' w ∘ₗ a)
    (S : Fin q → W') : a ∘ₗ arcProd A (π ∘ S) = arcProd A' S ∘ₗ a := by
  simp only [arcProd, List.ofFn_eq_map]
  exact comp_listProd a _ _ _ fun _ _ => h _

omit [AddCommGroup W] [Module (ZMod 2) W] in
/-- An endomorphism commuting with the arcs commutes with their products. -/
theorem commute_arcProd {A : W → Module.End (ZMod 2) H} {u : Module.End (ZMod 2) H}
    (h : ∀ w, Commute u (A w)) (S : Fin q → W) : Commute u (arcProd A S) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact h _

/-- An endomorphism commuting with the components commutes with their products. -/
theorem commute_compProd {f : C → Module.End (ZMod 2) H} {u : Module.End (ZMod 2) H} {L : List C}
    (h : ∀ t ∈ L, Commute u (f t)) : Commute u (compProd f L) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact h t ht

/-- Products of pairwise commuting factors do not depend on the order. -/
theorem compProd_perm {f : C → Module.End (ZMod 2) H} (hf : ∀ s t, Commute (f s) (f t))
    {L L' : List C} (h : L.Perm L') : compProd f L = compProd f L' :=
  (h.map f).prod_eq' (List.pairwise_of_forall_mem_list fun a ha b hb => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hb
    exact hf s t)

theorem compProd_append (f : C → Module.End (ZMod 2) H) (L L' : List C) :
    compProd f (L ++ L') = compProd f L * compProd f L' := by
  simp [compProd]

/-- The first factor of a product of commuting factors can be moved to the end. -/
theorem compProd_cons_eq {f : C → Module.End (ZMod 2) H} (hf : ∀ s t, Commute (f s) (f t)) (m : C)
    (L : List C) : compProd f L * f m = compProd f (m :: L) := by
  rw [compProd_perm hf (List.perm_append_singleton m L).symm, compProd_append]
  simp [compProd]

/-- A list without `none` is the image of a list. -/
theorem exists_map_some {L : List (Option C)} (hL : L.Nodup) (h : none ∉ L) :
    ∃ L₀ : List C, L = L₀.map some ∧ L₀.Nodup := by
  induction L with
  | nil => exact ⟨[], rfl, List.nodup_nil⟩
  | cons x L ih =>
    obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 fun e => h (e ▸ List.mem_cons_self)
    obtain ⟨L₀, rfl, h₀⟩ := ih (List.nodup_cons.1 hL).2 fun e => h (List.mem_cons_of_mem _ e)
    refine ⟨t :: L₀, rfl, List.nodup_cons.2 ⟨fun e => ?_, h₀⟩⟩
    exact (List.nodup_cons.1 hL).1 (List.mem_map_of_mem e)

/-- The polynomials in an endomorphism commute with what commutes with it. -/
theorem commute_aeval_left {ι : Type*} {v : Module.End (ZMod 2) H}
    {u : ι → Module.End (ZMod 2) H} (h : ∀ w, Commute v (u w)) (p : (ZMod 2)[X]) (w : ι) :
    Commute (aeval v p) (u w) := by
  have := comp_aeval (u w) (h w).eq.symm p
  exact this.symm

omit [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup W'] [Module (ZMod 2) W'] in
/-- A projection moved past a product of arcs that it sees with coefficients. -/
theorem comp_arcProd {v : Module.End (ZMod 2) H} {A : W → Module.End (ZMod 2) H}
    {A' : W' → Module.End (ZMod 2) H'} (r : W' → W) (μc : W' → (ZMod 2)[X])
    (δ δ₀ : H' →ₗ[ZMod 2] H)
    (hδ : ∀ w, δ ∘ₗ A' w = A (r w) ∘ₗ δ + aeval v (μc w) ∘ₗ δ₀)
    (hδ₀ : ∀ w, δ₀ ∘ₗ A' w = A (r w) ∘ₗ δ₀) (hvA : ∀ w, Commute v (A w)) {m : ℕ}
    (S : Fin (m + 1) → W') :
    δ ∘ₗ arcProd A' S = arcProd A (r ∘ S) ∘ₗ δ +
      ∑ j, aeval v (μc (S j)) ∘ₗ (arcProd A (r ∘ S ∘ j.succAbove) ∘ₗ δ₀) := by
  have hsucc : ∀ {p : ℕ} (T : Fin (p + 1) → W'),
      arcProd A' T = A' (T 0) * arcProd A' (T ∘ Fin.succ) :=
    fun T => by simp [arcProd, List.ofFn_succ]
  have hsucc' : ∀ {p : ℕ} (T : Fin (p + 1) → W),
      arcProd A T = A (T 0) * arcProd A (T ∘ Fin.succ) :=
    fun T => by simp [arcProd, List.ofFn_succ]
  induction m with
  | zero =>
    simp [arcProd, List.ofFn_succ, hδ]
    simp [Module.End.one_eq_id]
  | succ m ih =>
    have h0 : δ₀ ∘ₗ arcProd A' (S ∘ Fin.succ) = arcProd A (r ∘ S ∘ Fin.succ) ∘ₗ δ₀ := by
      simp only [arcProd, List.ofFn_eq_map]
      exact comp_listProd δ₀ _ _ _ fun _ _ => hδ₀ _
    have hcs : ∀ (g : H →ₗ[ZMod 2] H) (F : Fin (m + 1) → H' →ₗ[ZMod 2] H),
        g ∘ₗ ∑ j, F j = ∑ j, g ∘ₗ F j := fun g F => LinearMap.ext fun z => by simp
    rw [hsucc S, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hδ, LinearMap.add_comp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, ih (S ∘ Fin.succ), h0,
      LinearMap.comp_add, ← LinearMap.comp_assoc δ, ← Module.End.mul_eq_comp,
      show A (r (S 0)) * arcProd A (r ∘ S ∘ Fin.succ) = arcProd A (r ∘ S) from
        (hsucc' (r ∘ S)).symm, add_assoc]
    congr 1
    conv_rhs => rw [Fin.sum_univ_succ, Fin.succAbove_zero]
    rw [add_comm]
    congr 1
    rw [hcs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      ← ((commute_aeval_left hvA (μc ((S ∘ Fin.succ) j))) (r (S 0))).eq, Module.End.mul_eq_comp,
      hsucc' (r ∘ S ∘ j.succ.succAbove)]
    simp [Function.comp_def, Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Putting `none` into the list removes it from the possible roots. -/
theorem isRooted_map_some_append (cl : Option C → Option (Fin q)) (L : List C) :
    IsRooted cl (L.map some ++ [none]) ↔ IsRooted (fun t => cl (some t)) L := by
  refine forall_congr' fun c => ?_
  constructor
  · rintro ⟨_ | t, ⟨h1, h2⟩, hu⟩
    · simp at h2
    · exact ⟨t, ⟨h1, by simpa using h2⟩,
        fun s hs => Option.some.inj (hu (some s) ⟨hs.1, by simpa using hs.2⟩)⟩
  · rintro ⟨t, ⟨h1, h2⟩, hu⟩
    refine ⟨some t, ⟨h1, by simpa using h2⟩, ?_⟩
    rintro (_ | s) ⟨g1, g2⟩
    · simp at g2
    · exact congrArg some (hu s ⟨g1, by simpa using g2⟩)

/-- The clusters after the cluster `some x` has joined the cluster `y`. -/
def joinCluster (x : Fin (q + 1)) (y c : Option (Fin (q + 1))) : Option (Fin q) :=
  (if c = some x then y else c).bind (finSuccEquiv' x)

theorem joinCluster_none {x : Fin (q + 1)} {y : Option (Fin (q + 1))} :
    joinCluster x y none = none := by
  simp [joinCluster]

theorem joinCluster_succAbove {x : Fin (q + 1)} {y : Option (Fin (q + 1))} (i : Fin q) :
    joinCluster x y (some (x.succAbove i)) = some i := by
  simp [joinCluster, Fin.succAbove_ne x i]

theorem joinCluster_self {x : Fin (q + 1)} {y : Option (Fin (q + 1))} (hy : y ≠ some x) :
    joinCluster x y (some x) = joinCluster x y y := by
  simp [joinCluster, hy]

theorem joinCluster_eq_iff {x : Fin (q + 1)} {y : Option (Fin (q + 1))} (hy : y ≠ some x)
    (c c' : Option (Fin (q + 1))) :
    joinCluster x y c = joinCluster x y c' ↔
      c = c' ∨ (c = some x ∧ c' = y) ∨ (c = y ∧ c' = some x) := by
  have hinj : ∀ z z' : Option (Fin (q + 1)), z ≠ some x → z' ≠ some x →
      z.bind (finSuccEquiv' x) = z'.bind (finSuccEquiv' x) → z = z' := by
    intro z z' hz hz' h
    rcases z with _ | i <;> rcases z' with _ | i'
    · rfl
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (fun e => hz' (congrArg some e))
      simp at h
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun e => hz (congrArg some e))
      simp at h
    · exact congrArg some ((finSuccEquiv' x).injective h)
  unfold joinCluster
  constructor
  · intro h
    by_cases h1 : c = some x <;> by_cases h2 : c' = some x <;>
      simp only [h1, h2, if_true, if_false] at h
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inl ⟨h1, (hinj _ _ hy h2 h).symm⟩)
    · exact Or.inr (Or.inr ⟨hinj _ _ h1 hy h, h2⟩)
    · exact Or.inl (hinj _ _ h1 h2 h)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hy]

variable {v₀ fK : Module.End (ZMod 2) H₀} {v : Module.End (ZMod 2) H}
  {v' : Module.End (ZMod 2) H'} {d k : ℕ}

/-- **The bottom of a movie**: the knot itself, one component, one cluster. -/
theorem movieState_base [Unique C] (cl : C → Option (Fin 0))
    (proj : W →ₗ[ZMod 2] (Fin 0 → ZMod 2)) (A : W → Module.End (ZMod 2) H₀) :
    MovieState v₀ fK v₀ cl proj (fun _ : C => fK) A 0 0 := by
  refine ⟨LinearMap.id, LinearMap.id, fun _ => 1, fun _ L => if L = [] then 0 else 1, rfl, rfl,
    fun S => by simp [Matrix.det_fin_zero], fun S L hL => ?_⟩
  have hcl : ∀ (c : Option (Fin 0)) (t : C), cl t = c := fun c t => Subsingleton.elim _ _
  match L, hL with
  | [], _ =>
    have : IsRooted cl ([] : List C) := fun c =>
      ⟨default, ⟨hcl c _, List.not_mem_nil⟩, fun t _ => Subsingleton.elim _ _⟩
    simp only [rootInd, if_pos this, arcProd, compProd]
    simp
  | [t], _ =>
    have : ¬ IsRooted cl [t] := fun h => by
      obtain ⟨s, ⟨-, hs⟩, -⟩ := h none
      exact hs (List.mem_singleton.2 (Subsingleton.elim s t))
    simp only [rootInd, if_neg this, arcProd, compProd]
    simp
  | s :: t :: L, h =>
    exact absurd (Subsingleton.elim s t) fun e =>
      (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self)

section Steps

variable {cl : C → Option (Fin q)} {proj : W →ₗ[ZMod 2] (Fin q → ZMod 2)}
  {f : C → Module.End (ZMod 2) H} {A : W → Module.End (ZMod 2) H}

/-- **Transport** along a map with a left inverse that intertwines components and arcs. -/
theorem MovieState.transport (hs : MovieState v₀ fK v cl proj f A d k) (e : C ≃ C')
    {proj' : W' →ₗ[ZMod 2] (Fin q → ZMod 2)} (π : W' → W) (hπ : ∀ w, proj (π w) = proj' w)
    {f' : C' → Module.End (ZMod 2) H'} {A' : W' → Module.End (ZMod 2) H'}
    (a : H →ₗ[ZMod 2] H') (b : H' →ₗ[ZMod 2] H) (hba : b ∘ₗ a = LinearMap.id)
    (hva : a ∘ₗ v = v' ∘ₗ a) (hvb : b ∘ₗ v' = v ∘ₗ b) (hf : ∀ t, a ∘ₗ f t = f' (e t) ∘ₗ a)
    (hA : ∀ w, a ∘ₗ A (π w) = A' w ∘ₗ a) :
    MovieState v₀ fK v' (fun t => cl (e.symm t)) proj' f' A' d k := by
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  refine ⟨a ∘ₗ Φ, G ∘ₗ b, fun S => α (π ∘ S), fun S L => β (π ∘ S) (L.map e.symm),
    by rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, hva, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, hvb, ← LinearMap.comp_assoc, hG, LinearMap.comp_assoc],
    fun S => by simpa only [Function.comp_apply, hπ] using hα (π ∘ S), fun S L hL => ?_⟩
  have hr : rootInd (ZMod 2)[X] (fun t => cl (e.symm t)) L =
      rootInd (ZMod 2)[X] cl (L.map e.symm) := by
    refine rootInd_congr (forall_congr' fun c => ?_)
    exact e.symm.existsUnique_congr fun t => by simp
  have h1 : a ∘ₗ compProd f (L.map e.symm) = compProd f' L ∘ₗ a := by
    rw [compProd, compProd, List.map_map]
    exact comp_listProd a _ _ L fun t _ => by simp [hf]
  dsimp only
  rw [hr, ← hV (π ∘ S) _ (hL.map e.symm.injective), LinearMap.comp_assoc,
    ← LinearMap.comp_assoc Φ a, ← comp_mul a (comp_arcProd_eq a π hA S) h1,
    LinearMap.comp_assoc Φ _ a, ← LinearMap.comp_assoc _ a b, hba, LinearMap.id_comp]

/-- **A death** of the unknotted component `none`, on a cluster that has another component. -/
theorem MovieState.death {cl : Option C → Option (Fin q)}
    {f : Option C → Module.End (ZMod 2) H} (hs : MovieState v₀ fK v cl proj f A d k)
    {proj' : W' →ₗ[ZMod 2] (Fin q → ZMod 2)} (π : W' → W) (hπ : ∀ w, proj (π w) = proj' w)
    {f' : C → Module.End (ZMod 2) H'} {A' : W' → Module.End (ZMod 2) H'}
    (δ : H →ₗ[ZMod 2] H') (b : H' →ₗ[ZMod 2] H) (hvδ : δ ∘ₗ v = v' ∘ₗ δ)
    (hvb : b ∘ₗ v' = v ∘ₗ b) (hA : ∀ w, b ∘ₗ A' w = A (π w) ∘ₗ b)
    (hf : ∀ t, b ∘ₗ f' t = f (some t) ∘ₗ b) (hv : v ∘ₗ b ∘ₗ δ = f none)
    (hvA : ∀ w, Commute v (A w)) (hvf : ∀ t, Commute v (f t)) :
    MovieState v₀ fK v' (fun t => cl (some t)) proj' f' A' (d + 1) k := by
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  refine ⟨δ ∘ₗ Φ, G ∘ₗ b, fun S => α (π ∘ S), fun S L => β (π ∘ S) (L.map some ++ [none]),
    by rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, hvδ, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, hvb, ← LinearMap.comp_assoc, hG, LinearMap.comp_assoc],
    fun S => by simpa only [Function.comp_apply, hπ] using hα (π ∘ S), fun S L hL => ?_⟩
  have hnd : (L.map some ++ [none]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hL.map (Option.some_injective C), List.nodup_singleton _, by simp⟩
  have h1 : b ∘ₗ compProd f' L = compProd f (L.map some) ∘ₗ b := by
    rw [compProd, compProd, List.map_map]
    exact comp_listProd b _ _ L fun t _ => hf t
  have h2 : b ∘ₗ arcProd A' S = arcProd A (π ∘ S) ∘ₗ b := by
    simp only [arcProd, List.ofFn_eq_map]
    exact comp_listProd b _ _ _ fun _ _ => hA _
  have hc : Commute v (arcProd A (π ∘ S) * compProd f (L.map some)) :=
    (commute_arcProd hvA _).mul_right (commute_compProd fun t _ => hvf t)
  dsimp only
  rw [rootInd_congr (isRooted_map_some_append cl L).symm, ← hV (π ∘ S) _ hnd, pow_succ, mul_assoc,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ b, comp_mul b h2 h1]
  congr 1
  have e : compProd f (L.map some ++ [none]) = compProd f (L.map some) * (v ∘ₗ b ∘ₗ δ) := by
    simp [compProd, hv]
  rw [e, ← mul_assoc]
  refine LinearMap.ext fun z => ?_
  simp only [Module.End.mul_apply, LinearMap.comp_apply]
  have h := LinearMap.congr_fun hc.eq (b (δ (Φ z)))
  simp only [Module.End.mul_apply] at h
  rw [← h]
  exact (LinearMap.congr_fun hG _).symm

/-- **A split** of the component `m` into `some m` and `none`. -/
theorem MovieState.split (hs : MovieState v₀ fK v cl proj f A d k) (m : C)
    (hf : ∀ s t, Commute (f s) (f t))
    {f' : Option C → Module.End (ZMod 2) H'} (hf' : ∀ s t, Commute (f' s) (f' t))
    {proj' : W' →ₗ[ZMod 2] (Fin q → ZMod 2)} (π : W' → W) (hπ : ∀ w, proj (π w) = proj' w)
    {A' : W' → Module.End (ZMod 2) H'} (σ : H →ₗ[ZMod 2] H') (μ : H' →ₗ[ZMod 2] H)
    (hvσ : σ ∘ₗ v = v' ∘ₗ σ) (hvμ : μ ∘ₗ v' = v ∘ₗ μ) (hμσ : μ ∘ₗ σ = 0)
    (hv : μ ∘ₗ f' none ∘ₗ σ = v) (hfm : ∀ t, t ≠ m → μ ∘ₗ f' (some t) = f t ∘ₗ μ)
    (hfs : μ ∘ₗ (f' (some m) + f' none) = f m ∘ₗ μ) (hsq : f' none * f' none = 0)
    (hA : ∀ w, μ ∘ₗ A' w = A (π w) ∘ₗ μ) (hvA : ∀ w, Commute v (A w))
    (hvf : ∀ t, Commute v (f t)) :
    MovieState v₀ fK v' (fun t => cl (t.getD m)) proj' f' A' d (k + 1) := by
  classical
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  refine ⟨σ ∘ₗ Φ, G ∘ₗ μ, fun S => α (π ∘ S),
    fun S L => if none ∈ L ∨ some m ∈ L then
        β (π ∘ S) ((if none ∈ L ∧ some m ∈ L then [m] else []) ++
          (L.filterMap id).filter (· ≠ m))
      else 0,
    by rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, hvσ, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, hvμ, ← LinearMap.comp_assoc, hG, LinearMap.comp_assoc],
    fun S => by simpa only [Function.comp_apply, hπ] using hα (π ∘ S), fun S L hL => ?_⟩
  set L₀ := (L.filterMap id).filter (· ≠ m) with hL₀
  have hmem : ∀ t, t ∈ L₀ ↔ some t ∈ L ∧ t ≠ m := fun t => by simp [hL₀]
  have hnd₀ : L₀.Nodup :=
    (hL.filterMap fun x y z hx hy => by
      rw [Option.mem_def, id] at hx hy
      rw [hx, hy]).filter _
  set T : List (Option C) :=
    (if some m ∈ L then [some m] else []) ++ (if none ∈ L then [none] else []) with hT
  have hperm : L.Perm (L₀.map some ++ T) := by
    refine (List.perm_ext_iff_of_nodup hL ?_).2 fun x => ?_
    · rw [hT]
      split_ifs <;> simp [List.nodup_append, hnd₀.map (Option.some_injective C), hmem] <;>
        aesop
    · rw [hT]
      rcases x with _ | t
      · split_ifs with g1 g2 g3 <;> simp_all
      · by_cases e : t = m
        · subst e
          split_ifs with g1 g2 g3 <;> simp_all
        · split_ifs with g1 g2 g3 <;> simp_all
  set Z := compProd f L₀ with hZ
  have hrest : μ ∘ₗ compProd f' (L₀.map some) = Z ∘ₗ μ := by
    rw [hZ, compProd, compProd, List.map_map]
    exact comp_listProd μ _ _ L₀ fun t ht => hfm t ((hmem t).1 ht).2
  have hS : μ ∘ₗ arcProd A' S = arcProd A (π ∘ S) ∘ₗ μ := by
    simp only [arcProd, List.ofFn_eq_map]
    exact comp_listProd μ _ _ _ fun _ _ => hA _
  -- the value of the last factors
  have hlast : μ ∘ₗ compProd f' T ∘ₗ σ =
      if none ∈ L ∧ some m ∈ L then f m ∘ₗ v else if none ∈ L ∨ some m ∈ L then v else 0 := by
    have hsm : f' (some m) = (f' (some m) + f' none) + f' none := by
      rw [add_assoc, ZModModule.add_self, add_zero]
    have hcomm : f' (some m) * f' none = (f' (some m) + f' none) * f' none := by
      rw [add_mul, hsq, add_zero]
    rw [hT]
    by_cases g1 : some m ∈ L <;> by_cases g2 : none ∈ L <;> simp only [g1, g2, if_true, if_false,
      and_self, and_true, and_false, or_self, or_true, or_false, List.nil_append,
      List.append_nil, compProd, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    · rw [hcomm, Module.End.mul_eq_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ μ, hfs,
        LinearMap.comp_assoc, hv]
    · rw [hsm, LinearMap.add_comp, LinearMap.comp_add, ← LinearMap.comp_assoc σ, hfs,
        LinearMap.comp_assoc σ, hμσ, LinearMap.comp_zero, zero_add, hv]
    · exact hv
    · simpa [Module.End.one_eq_id] using hμσ
  have hpull : μ ∘ₗ (arcProd A' S * compProd f' L) ∘ₗ σ =
      (arcProd A (π ∘ S) * Z) ∘ₗ (μ ∘ₗ compProd f' T ∘ₗ σ) := by
    rw [compProd_perm hf' hperm, compProd_append, ← mul_assoc,
      Module.End.mul_eq_comp _ (compProd f' T),
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ μ, comp_mul μ hS hrest]
    simp only [LinearMap.comp_assoc]
  have hvv : v₀ * v₀ ^ k = v₀ ^ (k + 1) := (pow_succ' v₀ k).symm
  have hvd : v₀ ^ d * v₀ = v₀ * v₀ ^ d := ((Commute.refl v₀).pow_left d).eq
  have hroot : rootInd (ZMod 2)[X] (fun t : Option C => cl (t.getD m)) L =
      if none ∈ L ∨ some m ∈ L then
        rootInd (ZMod 2)[X] cl ((if none ∈ L ∧ some m ∈ L then [m] else []) ++ L₀) else 0 := by
    by_cases g : none ∈ L ∨ some m ∈ L
    · rw [if_pos g]
      refine rootInd_congr (forall_congr' fun c => ?_)
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, hu⟩
        refine ⟨x.getD m, ⟨h1, ?_⟩, fun t ht => ?_⟩
        · rcases x with _ | t <;> split_ifs with g' <;>
            simp_all
          exact fun e => h2 (e ▸ g'.2)
        · by_cases e : t = m
          · subst e
            have hno : ¬ (none ∈ L ∧ some t ∈ L) := fun g' => by
              rw [if_pos g'] at ht
              simp at ht
            rcases g with g | g
            · rw [← hu (some t) ⟨ht.1, fun h' => hno ⟨g, h'⟩⟩]
              rfl
            · rw [← hu none ⟨ht.1, fun h' => hno ⟨h', g⟩⟩]
              rfl
          · rw [← hu (some t) ⟨ht.1, fun h' => ht.2 (List.mem_append_right _
              ((hmem t).2 ⟨h', e⟩))⟩]
            rfl
      · rintro ⟨t, ⟨h1, h2⟩, hu⟩
        by_cases e : t = m
        · subst e
          have hno : ¬ (none ∈ L ∧ some t ∈ L) := fun g' => by
            rw [if_pos g'] at h2
            simp at h2
          rw [if_neg hno, List.nil_append] at h2 hu
          have huniq : ∀ x : Option C, cl (x.getD t) = c → x ∉ L → x = none ∨ x = some t := by
            rintro (_ | s) h3 h4
            · exact Or.inl rfl
            · refine Or.inr (congrArg some (hu s ⟨h3, fun h' => h4 ((hmem s).1 h').1⟩))
          rcases g with g | g
          · refine ⟨some t, ⟨h1, fun h' => hno ⟨g, h'⟩⟩, fun x hx => ?_⟩
            exact (huniq x hx.1 hx.2).resolve_left fun ex => hx.2 (ex ▸ g)
          · refine ⟨none, ⟨h1, fun h' => hno ⟨h', g⟩⟩, fun x hx => ?_⟩
            exact (huniq x hx.1 hx.2).resolve_right fun ex => hx.2 (ex ▸ g)
        · refine ⟨some t, ⟨h1, fun h' => h2 (List.mem_append_right _
            ((hmem t).2 ⟨h', e⟩))⟩, ?_⟩
          rintro x ⟨h3, h4⟩
          rcases x with _ | s
          · by_cases g' : none ∈ L ∧ some m ∈ L
            · exact absurd g'.1 h4
            · rw [if_neg g', List.nil_append] at hu
              exact absurd (hu m ⟨h3, fun h' => ((hmem m).1 h').2 rfl⟩) (Ne.symm e)
          · by_cases es : s = m
            · subst es
              by_cases g' : none ∈ L ∧ some s ∈ L
              · exact absurd g'.2 h4
              · rw [if_neg g', List.nil_append] at hu
                exact absurd (hu s ⟨h3, fun h' => ((hmem s).1 h').2 rfl⟩) (Ne.symm e)
            · refine congrArg some (hu s ⟨h3, fun h' => ?_⟩)
              rcases List.mem_append.1 h' with h' | h'
              · split_ifs at h'
                · exact es (List.mem_singleton.1 h')
                · simp at h'
              · exact h4 ((hmem s).1 h').1
    · rw [if_neg g, rootInd, if_neg]
      rw [not_or] at g
      intro hall
      obtain ⟨x, -, hu⟩ := hall (cl m)
      exact absurd ((hu none ⟨rfl, g.1⟩).trans (hu (some m) ⟨rfl, g.2⟩).symm) (by simp)
  rw [hroot]
  have hG' : ∀ X : Module.End (ZMod 2) H, Commute v X →
      G ∘ₗ (X ∘ₗ v) ∘ₗ Φ = v₀ * (G ∘ₗ X ∘ₗ Φ) := fun X hX => by
    rw [show X ∘ₗ v = v ∘ₗ X from hX.eq.symm, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ v G,
      hG, LinearMap.comp_assoc, Module.End.mul_eq_comp]
  have hcv : ∀ L' : List C, Commute v (arcProd A (π ∘ S) * compProd f L') := fun L' =>
    (commute_arcProd hvA _).mul_right (commute_compProd fun t _ => hvf t)
  dsimp only
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (_ * _) μ,
    ← LinearMap.comp_assoc _ σ, LinearMap.comp_assoc σ, hpull, hlast]
  by_cases g : none ∈ L ∨ some m ∈ L
  · simp only [if_pos g]
    have key : ∀ L' : List C, L'.Nodup → v₀ ^ d *
        (G ∘ₗ ((arcProd A (π ∘ S) * compProd f L') ∘ₗ v) ∘ₗ Φ) = v₀ ^ (k + 1) *
          (aeval v₀ (α (π ∘ S) * rootInd (ZMod 2)[X] cl L') +
            aeval v₀ (β (π ∘ S) L') * fK) := by
      intro L' hL'
      rw [hG' _ (hcv L'), ← mul_assoc, hvd, mul_assoc, hV _ _ hL', ← mul_assoc, hvv]
    by_cases g' : none ∈ L ∧ some m ∈ L
    · simp only [if_pos g', List.singleton_append, ← hL₀]
      rw [← key (m :: L₀) (List.nodup_cons.2 ⟨by simp [hmem], hnd₀⟩)]
      congr 2
      rw [← LinearMap.comp_assoc v, ← Module.End.mul_eq_comp _ (f m), mul_assoc,
        compProd_cons_eq hf m L₀]
    · simp only [if_neg g', List.nil_append]
      rw [← key L₀ hnd₀]
  · simp only [if_neg g, if_neg fun g' : none ∈ L ∧ some m ∈ L => g (Or.inl g'.1), mul_zero,
      map_zero, zero_mul, add_zero, LinearMap.comp_zero, LinearMap.zero_comp]

/-- The values of the terms of a merge within a cluster add up. -/
theorem sum_shifted_values {ι : Type*} [Fintype ι] (a₀ b₀ ρ : (ZMod 2)[X])
    (c a b : ι → (ZMod 2)[X]) :
    aeval v₀ (X : (ZMod 2)[X]) * (v₀ ^ k * (aeval v₀ (a₀ * ρ) + aeval v₀ b₀ * fK)) +
        ∑ j, aeval v₀ (X * c j) * (v₀ ^ k * (aeval v₀ (a j * ρ) + aeval v₀ (b j) * fK)) =
      v₀ ^ (k + 1) *
        (aeval v₀ ((a₀ + ∑ j, c j * a j) * ρ) + aeval v₀ (b₀ + ∑ j, c j * b j) * fK) := by
  rw [show v₀ ^ (k + 1) = aeval v₀ (X ^ (k + 1) : (ZMod 2)[X]) by simp,
    show v₀ ^ k = aeval v₀ (X ^ k : (ZMod 2)[X]) by simp]
  simp only [mul_add, ← mul_assoc, ← map_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← map_sum]
  rw [add_add_add_comm, ← add_mul]
  simp only [← map_add]
  refine congr_arg₂ (· + ·) (congrArg (aeval v₀) ?_) (congrArg (fun p => aeval v₀ p * fK) ?_)
  · simp only [add_mul, Finset.sum_mul, Finset.mul_sum]
    refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_) <;> ring
  · simp only [Finset.mul_sum]
    refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_) <;> ring

/-- The factors between the two maps of a merge within a cluster. -/
theorem merge_factor {ι : Type*} [Fintype ι] {fb R u P Z Zb : Module.End (ZMod 2) H}
    (c Q : ι → Module.End (ZMod 2) H) (hmain : fb * P * R = P * fb * R + ∑ j, c j * Q j)
    (hfr : fb * R + R * fb = u) (hRZ : Commute R Z) (h3 : Z * fb = Zb) (hfZb : fb * Zb = 0)
    (huP : Commute u P) :
    fb * P * (Z * R) * fb = u * (P * Zb) + ∑ j, c j * (Q j * Zb) := by
  have hfr' : fb * R = u + R * fb := by rw [← hfr, add_assoc, ZModModule.add_self, add_zero]
  rw [← hRZ.eq, mul_assoc _ (R * Z) fb, mul_assoc R, h3, ← mul_assoc, hmain, mul_assoc P fb R,
    hfr', mul_add, add_mul, add_mul, mul_assoc P (R * fb), mul_assoc R, hfZb, mul_zero, mul_zero,
    add_zero, ← huP.eq, mul_assoc, Finset.sum_mul]
  simp only [mul_assoc]

/-- **A merge within a cluster** of `none` into `some a`; the composite back is an arc `r` with
both ends in the cluster. -/
theorem MovieState.mergeWithin {cl : Option C → Option (Fin q)}
    {f : Option C → Module.End (ZMod 2) H} (hs : MovieState v₀ fK v cl proj f A d k) (a : C)
    (hf : ∀ s t, Commute (f s) (f t)) {f' : C → Module.End (ZMod 2) H'}
    {proj' : W' →ₗ[ZMod 2] (Fin q → ZMod 2)} (π : W' → W) (hπ : ∀ w, proj (π w) = proj' w)
    {A' : W' → Module.End (ZMod 2) H'} (μ : H →ₗ[ZMod 2] H') (σ : H' →ₗ[ZMod 2] H)
    (hvμ : μ ∘ₗ v = v' ∘ₗ μ) (hvσ : σ ∘ₗ v' = v ∘ₗ σ) (r : W) (hr : proj r = 0)
    (hσμ : σ ∘ₗ μ = A r) (hA : ∀ w, σ ∘ₗ A' w = A (π w) ∘ₗ σ)
    (hft : ∀ t, t ≠ a → σ ∘ₗ f' t = f (some t) ∘ₗ σ)
    (hfa : σ ∘ₗ f' a = (f (some a) + f none) ∘ₗ σ) (hsq : f none * f none = 0)
    (hfr : f none * A r + A r * f none = v) (hrt : ∀ t, t ≠ a → Commute (A r) (f (some t)))
    (hra : Commute (A r) (f (some a) + f none)) (κ : W → (ZMod 2)[X])
    (hκ : ∀ w, f none ∘ₗ A w = A w ∘ₗ f none + aeval v (κ w))
    (hκv : ∀ w, ∃ p, κ w = X * p) (hvA : ∀ w, Commute v (A w)) (hvf : ∀ t, Commute v (f t)) :
    MovieState v₀ fK v' (fun t => cl (some t)) proj' f' A' d (k + 1) := by
  classical
  choose κ' hκ' using hκv
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  obtain ⟨sub, hsub⟩ : ∃ sub : (Fin q → W) → Fin q → Fin q → W, ∀ S j,
      (Matrix.of fun i => proj (sub S j i)).det = 0 ∧
      f none ∘ₗ arcProd A S ∘ₗ A r = arcProd A S ∘ₗ f none ∘ₗ A r +
        ∑ j, aeval v (κ (S j)) ∘ₗ arcProd A (sub S j) := by
    cases q with
    | zero =>
      exact ⟨fun S _ => S, fun S j => Fin.elim0 j⟩
    | succ q =>
      refine ⟨fun S j => Fin.snoc (S ∘ j.succAbove) r, fun S j => ⟨?_, ?_⟩⟩
      · refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last q) fun i => ?_
        simp [hr]
      · have h := comp_arcProd (v := v) (A := A) (A' := A) id κ (f none) LinearMap.id
          (fun w => by simpa using hκ w) (fun w => by simp) hvA S
        rw [← LinearMap.comp_assoc, h, LinearMap.add_comp, LinearMap.comp_assoc]
        congr 1
        refine LinearMap.ext fun z => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show arcProd A (Fin.snoc (S ∘ i.succAbove) r) = arcProd A (S ∘ i.succAbove) * A r by
          simp only [arcProd]
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
          simp]
        rfl
  have hmain : ∀ S : Fin q → W, f none ∘ₗ arcProd A S ∘ₗ A r =
      arcProd A S ∘ₗ f none ∘ₗ A r + ∑ j, aeval v (κ (S j)) ∘ₗ arcProd A (sub S j) := by
    intro S
    cases q with
    | zero =>
      simp [arcProd, Module.End.one_eq_id]
    | succ q => exact (hsub S 0).2
  refine ⟨(μ ∘ₗ f none) ∘ₗ Φ, (G ∘ₗ f none) ∘ₗ σ,
    fun S => α (π ∘ S) + ∑ j, κ' (π (S j)) * α (sub (π ∘ S) j),
    fun S L => β (π ∘ S) (L.map some ++ [none]) +
      ∑ j, κ' (π (S j)) * β (sub (π ∘ S) j) (L.map some ++ [none]), ?_, ?_, fun S => ?_,
    fun S L hL => ?_⟩
  · rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, LinearMap.comp_assoc v,
      show f none ∘ₗ v = v ∘ₗ f none from (hvf none).eq.symm, ← LinearMap.comp_assoc, hvμ]
    simp only [LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hvσ, ← LinearMap.comp_assoc, LinearMap.comp_assoc v,
      show f none ∘ₗ v = v ∘ₗ f none from (hvf none).eq.symm, ← LinearMap.comp_assoc, hG]
    simp only [LinearMap.comp_assoc]
  · simp [Polynomial.mul_coeff_zero, hα, hπ, fun j => (hsub (π ∘ S) j).1]
  set g : C → Module.End (ZMod 2) H := fun t => if t = a then f (some a) + f none else f (some t)
  have h1 : σ ∘ₗ compProd f' L = compProd g L ∘ₗ σ :=
    comp_listProd σ _ _ L fun t _ => by
      simp only [g]
      split_ifs with e
      · subst e; exact hfa
      · exact hft t e
  have h2 : σ ∘ₗ arcProd A' S = arcProd A (π ∘ S) ∘ₗ σ := by
    simp only [arcProd, List.ofFn_eq_map]
    exact comp_listProd σ _ _ _ fun _ _ => hA _
  set Z := compProd g L with hZ
  set Zb := compProd f (L.map some ++ [none]) with hZb
  have hrZ : Commute (A r) Z := commute_compProd fun t _ => by
    simp only [g]
    split_ifs with e
    · exact hra
    · exact hrt t e
  have hnZ : Commute (f none) Z := commute_compProd fun t _ => by
    simp only [g]
    split_ifs with e
    · exact (hf _ _).add_right (hf _ _)
    · exact hf _ _
  have h3 : Z * f none = Zb := by
    have e : ∀ l : List C, compProd g l * f none = compProd f (l.map some) * f none := by
      intro l
      induction l with
      | nil => simp [compProd]
      | cons t l ih =>
        simp only [compProd, List.map_cons, List.prod_cons, mul_assoc] at ih ⊢
        rw [ih]
        simp only [g]
        split_ifs with e
        · subst e
          have hc : Commute (f none) ((l.map some).map f).prod :=
            Commute.list_prod_right _ _ fun x hx => by
              obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
              exact hf _ _
          rw [add_mul, ← mul_assoc (f none), hc.eq, mul_assoc _ (f none), hsq, mul_zero, add_zero]
        · rfl
    rw [hZ, hZb, e L]
    simp [compProd]
  have hfZb : f none * Zb = 0 := by
    rw [← h3, ← mul_assoc, hnZ.eq, mul_assoc, hsq, mul_zero]
  have hX : f none ∘ₗ σ ∘ₗ (arcProd A' S * compProd f' L) ∘ₗ μ ∘ₗ f none =
      v * (arcProd A (π ∘ S) * Zb) +
        ∑ j, aeval v (κ (π (S j))) * (arcProd A (sub (π ∘ S) j) * Zb) := by
    rw [← LinearMap.comp_assoc _ _ σ, comp_mul σ h2 h1, LinearMap.comp_assoc _ σ,
      ← LinearMap.comp_assoc (f none) μ σ, hσμ]
    refine Eq.trans ?_ (merge_factor _ _ ?_ hfr hrZ h3 hfZb (commute_arcProd hvA (π ∘ S)))
    · simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    · rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      exact hmain (π ∘ S)
  have hnd : (L.map some ++ [none]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hL.map (Option.some_injective C), List.nodup_singleton _, by simp⟩
  dsimp only
  rw [rootInd_congr (isRooted_map_some_append cl L).symm]
  rw [show ((G ∘ₗ f none) ∘ₗ σ) ∘ₗ (arcProd A' S * compProd f' L) ∘ₗ (μ ∘ₗ f none) ∘ₗ Φ =
      G ∘ₗ (f none ∘ₗ σ ∘ₗ (arcProd A' S * compProd f' L) ∘ₗ μ ∘ₗ f none) ∘ₗ Φ by
    simp only [LinearMap.comp_assoc], hX]
  have hval : ∀ (p : (ZMod 2)[X]) (T : Fin q → W),
      v₀ ^ d * (G ∘ₗ (aeval v p * (arcProd A T * Zb)) ∘ₗ Φ) = aeval v₀ p *
        (v₀ ^ k * (aeval v₀ (α T * rootInd (ZMod 2)[X] cl (L.map some ++ [none])) +
          aeval v₀ (β T (L.map some ++ [none])) * fK)) := by
    intro p T
    rw [Module.End.mul_eq_comp (aeval v p), LinearMap.comp_assoc Φ, ← LinearMap.comp_assoc _ _ G,
      comp_aeval G hG p, LinearMap.comp_assoc, ← Module.End.mul_eq_comp (aeval v₀ p), ← mul_assoc,
      show v₀ ^ d * aeval v₀ p = aeval v₀ p * v₀ ^ d by
        rw [← aeval_X_pow (R := ZMod 2), ← map_mul, ← map_mul, mul_comm], mul_assoc,
      hV T _ hnd]
  have hv1 : v = aeval v (X : (ZMod 2)[X]) := (aeval_X v).symm
  rw [show v * (arcProd A (π ∘ S) * Zb) =
      aeval v (X : (ZMod 2)[X]) * (arcProd A (π ∘ S) * Zb) by rw [← hv1],
    LinearMap.add_comp, LinearMap.comp_add, mul_add, hval]
  have hsum : ∀ F : Fin q → Module.End (ZMod 2) H,
      G ∘ₗ (∑ j, F j) ∘ₗ Φ = ∑ j, G ∘ₗ F j ∘ₗ Φ := fun F => LinearMap.ext fun z => by simp
  rw [hsum, Finset.mul_sum]
  simp only [hval, hκ']
  exact sum_shifted_values _ _ _ _ _ _

/-- **A merge of two clusters**: the component `none`, of the cluster `some x`, into `some a`, of
another cluster; the composite back is an arc with one end in each cluster. -/
theorem MovieState.mergeClusters {cl : Option C → Option (Fin (q + 1))}
    {proj : W →ₗ[ZMod 2] (Fin (q + 1) → ZMod 2)} {f : Option C → Module.End (ZMod 2) H}
    (hs : MovieState v₀ fK v cl proj f A d k) (a : C) {x : Fin (q + 1)} (hx : cl none = some x)
    (hy : cl (some a) ≠ some x) (hf : ∀ s t, Commute (f s) (f t))
    {f' : C → Module.End (ZMod 2) H'} {proj' : W' →ₗ[ZMod 2] (Fin q → ZMod 2)} (π : W' → W)
    (hπ : ∀ w i, proj' w i = proj (π w) (x.succAbove i) +
      if cl (some a) = some (x.succAbove i) then proj (π w) x else 0)
    {A' : W' → Module.End (ZMod 2) H'} (e : W)
    (he : ∀ i, proj e i =
      (if i = x then 1 else 0) + if cl (some a) = some i then 1 else 0)
    (μ : H →ₗ[ZMod 2] H') (σ : H' →ₗ[ZMod 2] H) (hvμ : μ ∘ₗ v = v' ∘ₗ μ)
    (hvσ : σ ∘ₗ v' = v ∘ₗ σ) (hσμ : σ ∘ₗ μ = A e)
    (hA : ∀ w, σ ∘ₗ A' w = A (π w) ∘ₗ σ)
    (hft : ∀ t, t ≠ a → σ ∘ₗ f' t = f (some t) ∘ₗ σ)
    (hfa : σ ∘ₗ f' a = (f (some a) + f none) ∘ₗ σ)
    (het : ∀ t, t ≠ a → Commute (A e) (f (some t)))
    (hea : Commute (A e) (f (some a) + f none)) :
    MovieState v₀ fK v' (fun t => joinCluster x (cl (some a)) (cl (some t))) proj' f' A' d k := by
  classical
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  refine ⟨μ ∘ₗ Φ, G ∘ₗ σ, fun S => α (Fin.snoc (π ∘ S) e),
    fun S L => β (Fin.snoc (π ∘ S) e) (L.map some) +
      (if a ∈ L then β (Fin.snoc (π ∘ S) e) (none :: (L.erase a).map some) else 0),
    by rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, hvμ, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, hvσ, ← LinearMap.comp_assoc, hG, LinearMap.comp_assoc],
    fun S => ?_, fun S L hL => ?_⟩
  · refine (hα (Fin.snoc (π ∘ S) e)).trans ?_
    -- add the column `x` to the column of the other cluster and expand the last row
    set M : Matrix (Fin (q + 1)) (Fin (q + 1)) (ZMod 2) :=
      Matrix.of fun i => proj (Fin.snoc (α := fun _ => W) (π ∘ S) e i) with hM
    set N : Matrix (Fin (q + 1)) (Fin (q + 1)) (ZMod 2) := Matrix.of fun i j =>
      M i j + if cl (some a) = some j then M i x else 0 with hN
    have hdet : M.det = N.det := by
      rcases hc : cl (some a) with _ | y
      · congr 1
        ext i j
        simp [hN, hc]
      · have hyx : y ≠ x := fun h => hy (by rw [hc, h])
        rw [← Matrix.det_updateCol_add_self M hyx]
        congr 1
        ext i j
        rw [Matrix.updateCol_apply]
        by_cases hj : j = y
        · subst hj; simp [hN, hc]
        · simp [hN, hc, hj, Ne.symm hj]
    rw [hdet, Matrix.det_succ_row N (Fin.last q), Fintype.sum_eq_single x]
    · have hsub : (N.submatrix (Fin.last q).succAbove x.succAbove).det =
          (Matrix.of fun i => proj' (S i)).det := by
        congr 1
        ext i j
        simp [hN, hM, Fin.succAbove_last, hπ]
      have hNx : N (Fin.last q) x = 1 := by simp [hN, hM, he, hy]
      rw [hsub, hNx, show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, one_mul]
    · intro j hj
      have hNj : N (Fin.last q) j = 0 := by
        simp only [hN, hM, Matrix.of_apply, Fin.snoc_last, he, if_neg hj]
        by_cases g : cl (some a) = some j <;> simp [g, hj, CharTwo.add_self_eq_zero]
      simp [hNj]
  set g : C → Module.End (ZMod 2) H := fun t => if t = a then f (some a) + f none else f (some t)
  have h1 : σ ∘ₗ compProd f' L = compProd g L ∘ₗ σ :=
    comp_listProd σ _ _ L fun t _ => by
      simp only [g]
      split_ifs with e'
      · subst e'; exact hfa
      · exact hft t e'
  have h2 : σ ∘ₗ arcProd A' S = arcProd A (π ∘ S) ∘ₗ σ := by
    simp only [arcProd, List.ofFn_eq_map]
    exact comp_listProd σ _ _ _ fun _ _ => hA _
  have hcomm : Commute (A e) (compProd g L) := commute_compProd fun t _ => by
    simp only [g]
    split_ifs with e'
    · exact hea
    · exact het t e'
  have h3 : arcProd A (Fin.snoc (π ∘ S) e) = arcProd A (π ∘ S) * A e := by
    simp only [arcProd, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
  have hnd : (L.map some).Nodup := hL.map (Option.some_injective C)
  have hnd' : (none :: (L.erase a).map some).Nodup :=
    List.nodup_cons.2 ⟨by simp, (hL.erase a).map (Option.some_injective C)⟩
  have hsplit : compProd g L = compProd f (L.map some) +
      if a ∈ L then compProd f (none :: (L.erase a).map some) else 0 := by
    have hg : ∀ l : List C, a ∉ l → compProd g l = compProd f (l.map some) := by
      intro l hl
      rw [compProd, compProd, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      simp [g, show t ≠ a from fun h => hl (h ▸ ht)]
    by_cases ha : a ∈ L
    · have hperm : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
      have hgc : ∀ s t, Commute (g s) (g t) := fun s t => by
        simp only [g]
        split_ifs <;>
          first
            | exact hf _ _
            | exact ((hf _ _).add_right (hf _ _))
            | exact ((hf _ _).add_left (hf _ _))
            | exact ((hf _ _).add_right (hf _ _)).add_left ((hf _ _).add_right (hf _ _))
      rw [if_pos ha, compProd_perm hgc hperm, compProd_perm hf (hperm.map some)]
      have hne : a ∉ L.erase a := fun h => ((hL.mem_erase_iff).1 h).1 rfl
      have hge := hg (L.erase a) hne
      simp only [compProd, List.map_cons, List.prod_cons] at hge ⊢
      rw [hge]
      simp [g, add_mul]
    · rw [if_neg ha, add_zero, hg L ha]
  -- roots
  set y := cl (some a) with hyd
  set cl' : C → Option (Fin q) := fun t => joinCluster x y (cl (some t)) with hcl'
  have hR1 : IsRooted cl (L.map some) ↔
      IsRooted cl' L ∧ ∀ t, t ∉ L → cl (some t) ≠ some x := by
    constructor
    · intro h
      have hnx : ∀ t, t ∉ L → cl (some t) ≠ some x := fun t ht hc => by
        obtain ⟨z, -, hu⟩ := h (some x)
        have h1 := hu none ⟨hx, by simp⟩
        have h2 := hu (some t) ⟨hc, by simpa using ht⟩
        exact absurd (h1.trans h2.symm) (by simp)
      refine ⟨fun c => ?_, hnx⟩
      obtain ⟨c₀, hc₀, rfl⟩ : ∃ c₀, c₀ ≠ some x ∧ joinCluster x y c₀ = c := by
        rcases c with _ | i
        · exact ⟨none, by simp, joinCluster_none⟩
        · exact ⟨some (x.succAbove i), by simp [Fin.succAbove_ne x i], joinCluster_succAbove i⟩
      obtain ⟨_ | t, ⟨h1, h2⟩, hu⟩ := h c₀
      · exact absurd (hx.symm.trans h1).symm hc₀
      · refine ⟨t, ⟨by rw [hcl', ← h1], by simpa using h2⟩, fun s hs => ?_⟩
        rcases (joinCluster_eq_iff hy _ _).1 hs.1 with h3 | ⟨h3, -⟩ | ⟨-, h3⟩
        · exact Option.some.inj (hu (some s) ⟨h3, by simpa using hs.2⟩)
        · exact absurd h3 (hnx s hs.2)
        · exact absurd h3 hc₀
    · rintro ⟨h, hnx⟩ c
      by_cases hc : c = some x
      · subst hc
        refine ⟨none, ⟨hx, by simp⟩, ?_⟩
        rintro (_ | t) ⟨g1, g2⟩
        · rfl
        · exact absurd g1 (hnx t (by simpa using g2))
      · obtain ⟨t, ⟨h1, h2⟩, hu⟩ := h (joinCluster x y c)
        refine ⟨some t, ⟨?_, by simpa using h2⟩, ?_⟩
        · rcases (joinCluster_eq_iff hy _ _).1 h1 with h3 | ⟨h3, -⟩ | ⟨-, h3⟩
          · exact h3
          · exact absurd h3 (hnx t h2)
          · exact absurd h3 hc
        · rintro (_ | s) ⟨g1, g2⟩
          · exact absurd (hx.symm.trans g1).symm hc
          · exact congrArg some (hu s ⟨by rw [hcl', ← g1], by simpa using g2⟩)
  have hR2 : a ∈ L → (IsRooted cl (none :: (L.erase a).map some) ↔
      IsRooted cl' L ∧ ∀ t, t ∉ L → cl (some t) ≠ y) := by
    intro ha
    have hmem : ∀ t, some t ∉ (none :: (L.erase a).map some) ↔ t ∉ L ∨ t = a := fun t => by
      simp only [List.mem_cons, List.mem_map, reduceCtorEq, false_or, Option.some.injEq,
        exists_eq_right, hL.mem_erase_iff]
      tauto
    constructor
    · intro h
      have hny : ∀ t, t ∉ L → cl (some t) ≠ y := fun t ht hc => by
        obtain ⟨z, -, hu⟩ := h y
        have h1 := hu (some a) ⟨hyd.symm, (hmem a).2 (Or.inr rfl)⟩
        have h2 := hu (some t) ⟨hc, (hmem t).2 (Or.inl ht)⟩
        exact ht (Option.some.inj (h2.trans h1.symm) ▸ ha)
      refine ⟨fun c => ?_, hny⟩
      obtain ⟨c₀, hc₀, rfl⟩ : ∃ c₀, c₀ ≠ y ∧ joinCluster x y c₀ = c := by
        rcases c with _ | i
        · by_cases g : y = none
          · exact ⟨some x, by simp [g], by rw [joinCluster_self hy, g, joinCluster_none]⟩
          · exact ⟨none, Ne.symm g, joinCluster_none⟩
        · by_cases g : y = some (x.succAbove i)
          · exact ⟨some x, Ne.symm hy, by rw [joinCluster_self hy, g, joinCluster_succAbove]⟩
          · exact ⟨some (x.succAbove i), Ne.symm g, joinCluster_succAbove i⟩
      obtain ⟨_ | t, ⟨h1, h2⟩, hu⟩ := h c₀
      · simp at h2
      · have ht : t ∉ L := ((hmem t).1 h2).resolve_right fun e' => hc₀ (by rw [← h1, e', hyd])
        refine ⟨t, ⟨by rw [hcl', ← h1], ht⟩, fun s hs => ?_⟩
        rcases (joinCluster_eq_iff hy _ _).1 hs.1 with h3 | ⟨-, h3⟩ | ⟨h3, -⟩
        · exact Option.some.inj (hu (some s) ⟨h3, (hmem s).2 (Or.inl hs.2)⟩)
        · exact absurd h3 hc₀
        · exact absurd h3 (hny s hs.2)
    · rintro ⟨h, hny⟩ c
      by_cases hc : c = y
      · subst hc
        refine ⟨some a, ⟨hyd.symm, (hmem a).2 (Or.inr rfl)⟩, ?_⟩
        rintro (_ | t) ⟨g1, g2⟩
        · simp at g2
        · exact congrArg some (((hmem t).1 g2).resolve_left fun g3 => hny t g3 g1)
      · obtain ⟨t, ⟨h1, h2⟩, hu⟩ := h (joinCluster x y c)
        refine ⟨some t, ⟨?_, (hmem t).2 (Or.inl h2)⟩, ?_⟩
        · rcases (joinCluster_eq_iff hy _ _).1 h1 with h3 | ⟨-, h3⟩ | ⟨h3, -⟩
          · exact h3
          · exact absurd h3 hc
          · exact absurd h3 (hny t h2)
        · rintro (_ | s) ⟨g1, g2⟩
          · simp at g2
          · have hs : s ∉ L := ((hmem s).1 g2).resolve_right fun e' => hc (by rw [← g1, e', hyd])
            exact congrArg some (hu s ⟨by rw [hcl', ← g1], hs⟩)
  have hroot : rootInd (ZMod 2)[X] cl' L = rootInd (ZMod 2)[X] cl (L.map some) +
      if a ∈ L then rootInd (ZMod 2)[X] cl (none :: (L.erase a).map some) else 0 := by
    by_cases h : IsRooted cl' L
    · obtain ⟨r, ⟨hr1, hr2⟩, hru⟩ := h (joinCluster x y y)
      have huniq : ∀ t, t ∉ L → cl (some t) = some x ∨ cl (some t) = y → t = r := by
        rintro t ht (g | g) <;> refine hru t ⟨?_, ht⟩
        · rw [hcl']; simp only [g, joinCluster_self hy]
        · rw [hcl']; simp only [g]
      rcases (joinCluster_eq_iff hy _ _).1 hr1 with g | ⟨g, -⟩ | ⟨g, g'⟩
      · -- the root of the joined cluster is in `y`
        have h1 : IsRooted cl (L.map some) := hR1.2 ⟨h, fun t ht hc =>
          hy (g.symm.trans (huniq t ht (Or.inl hc) ▸ hc))⟩
        simp only [rootInd, if_pos h, if_pos h1]
        split_ifs with ha hneg
        · exact absurd g (((hR2 ha).1 hneg).2 r hr2)
        all_goals simp
      · -- the root is in `x`
        have h1 : ¬ IsRooted cl (L.map some) := fun h1 => (hR1.1 h1).2 r hr2 g
        have ha : a ∈ L := by
          by_contra ha
          exact hy ((hyd.trans (congrArg (fun t => cl (some t))
            (huniq a ha (Or.inr hyd.symm)))).trans g)
        have h2 : IsRooted cl (none :: (L.erase a).map some) := (hR2 ha).2 ⟨h, fun t ht hc =>
          hy (hc.symm.trans (huniq t ht (Or.inr hc) ▸ g))⟩
        simp [rootInd, h, h1, h2, ha]
      · exact absurd g' (Ne.symm hy).symm
    · have h1 : ¬ IsRooted cl (L.map some) := fun h1 => h (hR1.1 h1).1
      simp only [rootInd, if_neg h, if_neg h1]
      split_ifs with ha h2
      · exact absurd ((hR2 ha).1 h2).1 h
      all_goals simp
  dsimp only
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ σ, comp_mul σ h2 h1, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc Φ μ σ, hσμ, ← LinearMap.comp_assoc Φ (A e), ← Module.End.mul_eq_comp,
    mul_assoc, ← hcomm.eq, ← mul_assoc, ← h3, hsplit, mul_add, LinearMap.add_comp,
    LinearMap.comp_add, mul_add, hV _ _ hnd, hroot]
  by_cases ha : a ∈ L
  · simp only [if_pos ha]
    rw [hV _ _ hnd', ← mul_add, mul_add (α _), map_add, map_add, add_mul]
    congr 1
    abel
  · simp [if_neg ha]

/-- **A birth** of the unknotted component `none`, a cluster of its own. -/
theorem MovieState.birth (hs : MovieState v₀ fK v cl proj f A d k)
    {proj' : W' →ₗ[ZMod 2] (Fin (q + 1) → ZMod 2)} {f' : Option C → Module.End (ZMod 2) H'}
    (hf' : ∀ s t, Commute (f' s) (f' t)) {A' : W' → Module.End (ZMod 2) H'} (r : W' → W)
    (hr : ∀ w i, proj (r w) i = proj' w (Fin.castSucc i)) (μc : W' → (ZMod 2)[X])
    (hμc : ∀ w, (μc w).coeff 0 = proj' w (Fin.last q))
    (b : H →ₗ[ZMod 2] H') (δ δ₀ : H' →ₗ[ZMod 2] H) (hvb : b ∘ₗ v = v' ∘ₗ b)
    (hvδ : δ ∘ₗ v' = v ∘ₗ δ) (hδb : δ ∘ₗ b = 0) (hδ₀b : δ₀ ∘ₗ b = LinearMap.id)
    (hδ : ∀ w, δ ∘ₗ A' w = A (r w) ∘ₗ δ + aeval v (μc w) ∘ₗ δ₀)
    (hδ₀ : ∀ w, δ₀ ∘ₗ A' w = A (r w) ∘ₗ δ₀) (hvA : ∀ w, Commute v (A w))
    (hft : ∀ t, b ∘ₗ f t = f' (some t) ∘ₗ b) (hfn : f' none ∘ₗ b = 0) :
    MovieState v₀ fK v'
      (fun t : Option C => t.elim (some (Fin.last q)) fun t => (cl t).map Fin.castSucc)
      proj' f' A' d k := by
  classical
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  refine ⟨b ∘ₗ Φ, G ∘ₗ δ, fun S => ∑ j, μc (S j) * α (r ∘ S ∘ j.succAbove),
    fun S L => if none ∈ L then 0 else
      ∑ j, μc (S j) * β (r ∘ S ∘ j.succAbove) (L.filterMap id),
    by rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, hvb, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, hvδ, ← LinearMap.comp_assoc, hG, LinearMap.comp_assoc],
    fun S => ?_, fun S L hL => ?_⟩
  · rw [Matrix.det_succ_column _ (Fin.last q), Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (Matrix.of fun i => proj' (S i)).submatrix j.succAbove (Fin.last q).succAbove =
        Matrix.of fun i => proj ((r ∘ S ∘ j.succAbove) i) := by
      ext i l
      simp [hr, Fin.succAbove_last]
    rw [hsub, show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Matrix.of_apply,
      Polynomial.mul_coeff_zero, hμc, hα]
  dsimp only
  by_cases hn : none ∈ L
  · have h0 : compProd f' L ∘ₗ b = 0 := by
      rw [compProd_perm hf' ((List.perm_cons_erase hn).trans
        (List.perm_append_singleton none (L.erase none)).symm), compProd_append]
      simp [compProd, Module.End.mul_eq_comp, LinearMap.comp_assoc, hfn]
    have hroot : ¬ IsRooted
        (fun t : Option C => t.elim (some (Fin.last q)) fun t => (cl t).map Fin.castSucc) L := by
      intro h
      obtain ⟨_ | t, ⟨h1, h2⟩, -⟩ := h (some (Fin.last q))
      · exact h2 hn
      · obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 h1
        exact Fin.castSucc_ne_last i hi
    rw [rootInd, if_neg hroot, if_pos hn]
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [← LinearMap.comp_assoc Φ b, h0]
    simp
  · obtain ⟨L₀, rfl, hL₀⟩ := exists_map_some hL hn
    have h1 : compProd f' (L₀.map some) ∘ₗ b = b ∘ₗ compProd f L₀ := by
      rw [compProd, compProd, List.map_map]
      exact (comp_listProd b _ _ L₀ fun t _ => hft t).symm
    have hL₀' : (L₀.map some).filterMap id = L₀ := by simp
    have hroot : rootInd (ZMod 2)[X]
        (fun t : Option C => t.elim (some (Fin.last q)) fun t => (cl t).map Fin.castSucc)
        (L₀.map some) = rootInd (ZMod 2)[X] cl L₀ := by
      refine rootInd_congr ?_
      refine ⟨fun h c => ?_, fun h c => ?_⟩
      · obtain ⟨_ | t, ⟨h1, h2⟩, hu⟩ := h (c.map Fin.castSucc)
        · rcases c with _ | i
          · simp at h1
          · exact absurd (Option.some.inj h1).symm (Fin.castSucc_ne_last i)
        · refine ⟨t, ⟨Option.map_injective (Fin.castSucc_injective q) h1, by simpa using h2⟩,
            fun s hs => ?_⟩
          exact Option.some.inj (hu (some s) ⟨congrArg (Option.map Fin.castSucc) hs.1,
            by simpa using hs.2⟩)
      · by_cases hc : c = some (Fin.last q)
        · subst hc
          refine ⟨none, ⟨rfl, by simp⟩, ?_⟩
          rintro (_ | t) ⟨g1, -⟩
          · rfl
          · obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 g1
            exact absurd hi (Fin.castSucc_ne_last i)
        · obtain ⟨c₀, rfl⟩ : ∃ c₀ : Option (Fin q), c₀.map Fin.castSucc = c := by
            rcases c with _ | i
            · exact ⟨none, rfl⟩
            · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
              · exact ⟨some i', rfl⟩
              · exact absurd rfl hc
          obtain ⟨t, ⟨h1, h2⟩, hu⟩ := h c₀
          refine ⟨some t, ⟨congrArg (Option.map Fin.castSucc) h1, by simpa using h2⟩, ?_⟩
          rintro (_ | s) ⟨g1, g2⟩
          · exact absurd g1.symm hc
          · exact congrArg some (hu s ⟨Option.map_injective (Fin.castSucc_injective q) g1,
              by simpa using g2⟩)
    have hX : δ ∘ₗ (arcProd A' S * compProd f' (L₀.map some)) ∘ₗ b =
        ∑ j, aeval v (μc (S j)) * (arcProd A (r ∘ S ∘ j.succAbove) * compProd f L₀) := by
      rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc,
        ← LinearMap.comp_assoc, comp_arcProd r μc δ δ₀ hδ hδ₀ hvA S, LinearMap.add_comp,
        LinearMap.comp_assoc b δ, hδb, LinearMap.comp_zero, zero_add]
      refine LinearMap.ext fun z => ?_
      have hz : ∀ y, δ₀ (b y) = y := fun y => LinearMap.congr_fun hδ₀b y
      simp [hz]
    rw [hroot, if_neg hn, hL₀']
    have hsum : ∀ F : Fin (q + 1) → Module.End (ZMod 2) H,
        G ∘ₗ (∑ j, F j) ∘ₗ Φ = ∑ j, G ∘ₗ F j ∘ₗ Φ := fun F => LinearMap.ext fun z => by simp
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (b ∘ₗ Φ), ← LinearMap.comp_assoc Φ b,
      LinearMap.comp_assoc b, hX, hsum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcp : Commute (aeval v₀ (μc (S j))) (v₀ ^ d) ∧ Commute (aeval v₀ (μc (S j))) (v₀ ^ k) := by
      constructor <;>
        simp only [← aeval_X_pow (R := ZMod 2) (x := v₀), commute_iff_eq, ← map_mul, mul_comm]
    rw [Module.End.mul_eq_comp (aeval v (μc (S j))), LinearMap.comp_assoc Φ,
      ← LinearMap.comp_assoc _ _ G, comp_aeval G hG, LinearMap.comp_assoc,
      ← Module.End.mul_eq_comp (aeval v₀ (μc (S j))), ← mul_assoc, ← hcp.1.eq, mul_assoc,
      hV _ _ hL₀, ← mul_assoc, hcp.2.eq, mul_assoc, mul_add, ← mul_assoc _ _ fK, ← map_mul,
      ← map_mul, ← mul_assoc (μc (S j))]

end Steps

/-- **The top of a movie.**  At a knot with one cluster there are maps `Φ`, `G` and an injective
`θ`, commuting with the variable, with `v₀ ^ d G Φ = v₀ ^ k θ`. -/
theorem MovieState.exists_maps [Unique C] {cl : C → Option (Fin 0)}
    {proj : W →ₗ[ZMod 2] (Fin 0 → ZMod 2)} {f : C → Module.End (ZMod 2) H}
    {A : W → Module.End (ZMod 2) H} (hs : MovieState v₀ fK v cl proj f A d k)
    (hfK : fK * fK = 0) (hvK : Commute v₀ fK)
    (hinj : ∀ p : (ZMod 2)[X], p.coeff 0 = 1 → Function.Injective (aeval v₀ p)) :
    ∃ (Φ : H₀ →ₗ[ZMod 2] H) (G : H →ₗ[ZMod 2] H₀) (θ : Module.End (ZMod 2) H₀),
      (∀ x, Φ (v₀ x) = v (Φ x)) ∧ (∀ y, G (v y) = v₀ (G y)) ∧ (∀ x, θ (v₀ x) = v₀ (θ x)) ∧
        Function.Injective θ ∧ ∀ x, (v₀ ^ d) (G (Φ x)) = (v₀ ^ k) (θ x) := by
  obtain ⟨Φ, G, α, β, hΦ, hG, hα, hV⟩ := hs
  have hroot : IsRooted cl [] := fun c =>
    ⟨default, ⟨Subsingleton.elim _ _, List.not_mem_nil⟩, fun t _ => Subsingleton.elim _ _⟩
  have h1 : (α Fin.elim0).coeff 0 = 1 := (hα _).trans Matrix.det_fin_zero
  have hK : ∀ p : (ZMod 2)[X], Commute (aeval v₀ p) fK := fun p =>
    commute_aeval_left (u := fun _ : Unit => fK) (fun _ => hvK) p ()
  set θ : Module.End (ZMod 2) H₀ :=
    aeval v₀ (α Fin.elim0) + aeval v₀ (β Fin.elim0 []) * fK with hθ
  have hvθ : Commute v₀ θ := by
    refine Commute.add_right ?_ (Commute.mul_right ?_ hvK) <;>
      exact (commute_aeval_left (u := fun _ : Unit => v₀) (fun _ => Commute.refl v₀) _ ()).symm
  refine ⟨Φ, G, θ, fun x => LinearMap.congr_fun hΦ x, fun y => LinearMap.congr_fun hG y,
    fun x => (LinearMap.congr_fun hvθ.eq x).symm, ?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_zero θ).2 fun z hz => ?_
    have hfz : fK z = 0 := by
      refine hinj _ h1 (Eq.trans ?_ (map_zero _).symm)
      have h := congrArg fK hz
      simp only [hθ, LinearMap.add_apply, map_add, Module.End.mul_apply, map_zero] at h
      have e1 : fK (aeval v₀ (α Fin.elim0) z) = aeval v₀ (α Fin.elim0) (fK z) :=
        (LinearMap.congr_fun (hK _).eq z).symm
      have e2 : fK (aeval v₀ (β Fin.elim0 []) (fK z)) = 0 := by
        have := LinearMap.congr_fun (hK (β Fin.elim0 [])).eq (fK z)
        simp only [Module.End.mul_apply] at this
        rw [← this, ← Module.End.mul_apply fK fK, hfK]
        simp
      simpa [e1, e2] using h
    refine hinj _ h1 (Eq.trans ?_ (map_zero _).symm)
    simpa [hθ, hfz] using hz
  · have h := LinearMap.congr_fun (hV Fin.elim0 [] List.nodup_nil) x
    rw [rootInd, if_pos hroot, mul_one] at h
    simpa [arcProd, compProd, hθ, Module.End.one_eq_id] using h

/-- If torsion is killed by powers of the variable, a polynomial with constant term one is
injective. -/
theorem aeval_injective_of_coeff_zero {v₀ : Module.End (ZMod 2) H₀}
    (hpow : ∀ p : (ZMod 2)[X], p ≠ 0 → ∀ x, aeval v₀ p x = 0 → ∃ T : ℕ, (v₀ ^ T) x = 0)
    (p : (ZMod 2)[X]) (hp : p.coeff 0 = 1) : Function.Injective (aeval v₀ p) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨T, hT⟩ := hpow p (fun e => by simp [e] at hp) x hx
  obtain ⟨r, hr⟩ : ∃ r, p - 1 = X * r := Polynomial.X_dvd_iff.2 (by simp [hp])
  rw [sub_eq_iff_eq_add'] at hr
  have h1 : ∀ y, aeval v₀ p y = 0 → v₀ (aeval v₀ r y) = y := fun y hy => by
    rw [hr] at hy
    simp only [map_add, map_one, map_mul, aeval_X, LinearMap.add_apply, Module.End.one_apply,
      Module.End.mul_apply] at hy
    rw [← neg_eq_of_add_eq_zero_right hy, ZModModule.neg_eq_self]
  have h2 : ∀ m : ℕ, ((aeval v₀ r) ^ m) ((v₀ ^ m) x) = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hc : Commute (aeval v₀ r) v₀ :=
        commute_aeval_left (u := fun _ : Unit => v₀) (fun _ => Commute.refl v₀) r ()
      rw [← Module.End.mul_apply, ← hc.mul_pow, pow_succ, Module.End.mul_apply, hc.eq,
        Module.End.mul_apply, h1 x hx, ← hc.eq, hc.mul_pow, Module.End.mul_apply, ih]
  rw [← h2 T, hT, map_zero]

/-- A power of the variable passes a map that passes the variable. -/
theorem map_pow_apply {u : Module.End (ZMod 2) H} {u' : Module.End (ZMod 2) H'}
    (g : H →ₗ[ZMod 2] H') (hg : ∀ y, g (u y) = u' (g y)) (e : ℕ) (y : H) :
    g ((u ^ e) y) = (u' ^ e) (g y) := by
  induction e generalizing y with
  | zero => simp
  | succ e ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hg, ih]; rfl

/-- **The bound at the top.**  A power of the variable killing the torsion of the top gives one
that kills the torsion of the bottom. -/
theorem MovieState.pow_apply_eq_zero [Unique C] {cl : C → Option (Fin 0)}
    {proj : W →ₗ[ZMod 2] (Fin 0 → ZMod 2)} {f : C → Module.End (ZMod 2) H}
    {A : W → Module.End (ZMod 2) H} (hs : MovieState v₀ fK v cl proj f A d k)
    (hfK : fK * fK = 0) (hvK : Commute v₀ fK)
    (hpow : ∀ p : (ZMod 2)[X], p ≠ 0 → ∀ x, aeval v₀ p x = 0 → ∃ T : ℕ, (v₀ ^ T) x = 0) {N : ℕ}
    (hN : ∀ y, (∃ T : ℕ, (v ^ T) y = 0) → (v ^ N) y = 0) {x : H₀}
    (hx : ∃ T : ℕ, (v₀ ^ T) x = 0) : (v₀ ^ (max N d - d + k)) x = 0 := by
  obtain ⟨Φ, G, θ, hΦ, hG, hθ, hinj, h⟩ :=
    hs.exists_maps hfK hvK (aeval_injective_of_coeff_zero hpow)
  obtain ⟨T, hT⟩ := hx
  have hy : (v ^ max N d) (Φ x) = 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (le_max_left N d)
    rw [he, add_comm, pow_add, Module.End.mul_apply,
      hN _ ⟨T, by rw [← map_pow_apply Φ hΦ, hT, map_zero]⟩, map_zero]
  refine hinj (Eq.trans ?_ (map_zero θ).symm)
  rw [map_pow_apply θ hθ, pow_add, Module.End.mul_apply, ← h x, ← Module.End.mul_apply, ← pow_add,
    Nat.sub_add_cancel (le_max_right N d), ← map_pow_apply G hG, hy, map_zero]

end Grid

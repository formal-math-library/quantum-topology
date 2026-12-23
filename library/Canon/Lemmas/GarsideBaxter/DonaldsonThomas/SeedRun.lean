import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.GluedRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun

/-!
# Runs of mutations between whole seeds

The seed of an `m`-triangulation has as indices all vertices but the marked points; those on
boundary intervals are frozen.  A run of mutations at inner vertices joins two such seeds when a
bijection of all their vertices, extending a bijection of the inner ones, carries the exchange
matrix at the end of the run to that of the second seed at every pair with an inner member.
Entries between two frozen vertices play no part.  A condition can be put on that bijection,
to follow the frozen vertices along.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.IsSeedRunWith`: a run between whole seeds, with a condition on
  the bijection of all vertices.
* `GarsideBaxter.DonaldsonThomas.IsSeedRun`: a run between whole seeds.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsSeedRunWith.exchange`: the matrix on the inner vertices.
* `GarsideBaxter.DonaldsonThomas.IsSeedRunWith.comp`, `IsSeedRunWith.symm`: composition and
  inverse.
* `GarsideBaxter.DonaldsonThomas.SideIso.isSeedRun`: the same gluing up to names and turns.
-/

open Cluster

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

/-- A mutation at a vertex of `U` keeps agreement of two matrices at the pairs that meet `U`. -/
theorem foldl_matrixMutation_of_agree {A B : Type*} [DecidableEq A] [DecidableEq B] {e : A → B}
    (he : Function.Injective e) {U : Set A} :
    ∀ {ks : List A}, (∀ k ∈ ks, k ∈ U) → ∀ {η : Matrix B B ℤ} {ε : Matrix A A ℤ},
      (∀ a b, a ∈ U ∨ b ∈ U → η (e a) (e b) = ε a b) → ∀ a b, a ∈ U ∨ b ∈ U →
      (ks.map e).foldl (matrixMutation id) η (e a) (e b) =
        ks.foldl (matrixMutation id) ε a b := by
  intro ks
  induction ks with
  | nil => exact fun _ _ _ h => h
  | cons k ks ih =>
    intro hU η ε h a b hab
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    refine ih (fun l hl => hU l (List.mem_cons_of_mem _ hl)) (fun a b hab => ?_) a b hab
    have hk := hU k List.mem_cons_self
    simp [matrixMutation, he.eq_iff, h a b hab, h a k (.inr hk), h k b (.inl hk)]

variable {F F' F'' E E' E'' : Type*} [Fintype F] [Fintype F'] [Fintype F'']
  {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} {side'' : F'' → Fin 3 → E''} {m : ℕ}

variable (side m) in
/-- The inner vertices among all vertices. -/
def innerVertices : Set (Quot (VertexGlued side m)) :=
  Set.range fun v : InnerVertex side m => v.1

omit [Fintype F] in
/-- An inner vertex is one of them. -/
theorem val_mem_innerVertices (v : InnerVertex side m) : v.1 ∈ innerVertices side m :=
  ⟨v, rfl⟩

open Classical in
variable (side side' m) in
/-- **A run between whole seeds with the condition `C`**: a bijection of all vertices that extends
`σ` and satisfies `C` carries the exchange matrix after the run to the second one at every pair
with an inner member. -/
def IsSeedRunWith (C : Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m) → Prop)
    (ks : List (InnerVertex side m)) (σ : InnerVertex side' m ≃ InnerVertex side m) : Prop :=
  ∃ τ : Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m), C τ ∧ (∀ v, τ v.1 = (σ v).1) ∧
    ∀ a b, a ∈ innerVertices side' m ∨ b ∈ innerVertices side' m →
      (ks.map fun v => v.1).foldl (matrixMutation id) (vertexExchange side m) (τ a) (τ b) =
        vertexExchange side' m a b

variable (side side' m) in
/-- **A run between whole seeds**: some bijection of all vertices that extends `σ` carries the
exchange matrix after the run to the second one. -/
abbrev IsSeedRun (ks : List (InnerVertex side m))
    (σ : InnerVertex side' m ≃ InnerVertex side m) : Prop :=
  IsSeedRunWith side side' m (fun _ => True) ks σ

namespace IsSeedRunWith

variable {ks : List (InnerVertex side m)} {σ : InnerVertex side' m ≃ InnerVertex side m}

omit [Fintype F] [Fintype F'] in
/-- A relabelling keeps the inner vertices. -/
theorem mem_iff {τ : Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m)}
    (hτ : ∀ v, τ v.1 = (σ v).1) (a : Quot (VertexGlued side' m)) :
    τ a ∈ innerVertices side m ↔ a ∈ innerVertices side' m := by
  refine ⟨fun ⟨w, hw⟩ => ⟨σ.symm w, τ.injective ?_⟩, ?_⟩
  · rw [hτ, σ.apply_symm_apply]
    exact hw
  · rintro ⟨v, rfl⟩
    exact ⟨σ v, (hτ v).symm⟩

variable (side m) in
/-- The empty run. -/
theorem refl {C : Quot (VertexGlued side m) ≃ Quot (VertexGlued side m) → Prop}
    (hC : C (Equiv.refl _)) : IsSeedRunWith side side m C [] (Equiv.refl _) :=
  ⟨Equiv.refl _, hC, fun _ => rfl, fun _ _ _ => rfl⟩

variable {C : Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m) → Prop}
  {C' : Quot (VertexGlued side'' m) ≃ Quot (VertexGlued side' m) → Prop}
  {C'' : Quot (VertexGlued side'' m) ≃ Quot (VertexGlued side m) → Prop}

omit [Fintype F''] in
/-- A weaker condition. -/
theorem mono {D : Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m) → Prop}
    (h : IsSeedRunWith side side' m C ks σ) (hCD : ∀ τ, C τ → D τ) :
    IsSeedRunWith side side' m D ks σ :=
  let ⟨τ, hτC, hτ, hε⟩ := h
  ⟨τ, hCD τ hτC, hτ, hε⟩

/-- **Composition.** -/
theorem comp (h : IsSeedRunWith side side' m C ks σ) {ls : List (InnerVertex side' m)}
    {σ' : InnerVertex side'' m ≃ InnerVertex side' m}
    (h' : IsSeedRunWith side' side'' m C' ls σ')
    (hC : ∀ τ τ', C τ → C' τ' → C'' (τ'.trans τ)) :
    IsSeedRunWith side side'' m C'' (ks ++ ls.map σ) (σ'.trans σ) := by
  classical
  obtain ⟨τ, hτC, hτ, hε⟩ := h
  obtain ⟨τ', hτC', hτ', hε'⟩ := h'
  refine ⟨τ'.trans τ, hC τ τ' hτC hτC', fun v => by simp [hτ', hτ], fun a b hab => ?_⟩
  have hmap : (ls.map σ).map (fun v => v.1) = (ls.map fun v => v.1).map τ := by
    simp [List.map_map, Function.comp_def, hτ]
  rw [List.map_append, List.foldl_append, hmap, Equiv.trans_apply, Equiv.trans_apply,
    foldl_matrixMutation_of_agree τ.injective (U := innerVertices side' m) (by simp [innerVertices])
      hε _ _ (hab.imp (mem_iff hτ' a).2 (mem_iff hτ' b).2)]
  exact hε' a b hab

/-- **The inverse.** -/
theorem symm {D : Quot (VertexGlued side m) ≃ Quot (VertexGlued side' m) → Prop}
    (h : IsSeedRunWith side side' m C ks σ)
    (hC : ∀ τ, (∀ a, τ a ∈ innerVertices side m ↔ a ∈ innerVertices side' m) → C τ → D τ.symm) :
    IsSeedRunWith side' side m D (ks.reverse.map σ.symm) σ.symm := by
  classical
  obtain ⟨τ, hτC, hτ, hε⟩ := h
  have hτ' : ∀ v, τ.symm v.1 = (σ.symm v).1 := fun v => by
    rw [Equiv.symm_apply_eq, hτ, σ.apply_symm_apply]
  refine ⟨τ.symm, hC τ (mem_iff hτ) hτC, hτ', fun a b hab => ?_⟩
  have hmap : (ks.reverse.map σ.symm).map (fun v => v.1) =
      (ks.map fun v => v.1).reverse.map τ.symm := by
    simp [List.map_map, List.map_reverse, Function.comp_def, hτ']
  rw [hmap, foldl_matrixMutation_of_agree τ.symm.injective (U := innerVertices side m)
    (by simp [innerVertices])
    (ε := (ks.map fun v => v.1).foldl (matrixMutation id) (vertexExchange side m))
    (fun c d hcd => (hε _ _ (hcd.imp (fun hc => (mem_iff hτ _).1 (by simpa using hc))
      fun hd => (mem_iff hτ _).1 (by simpa using hd))).symm.trans (by simp)) a b hab,
    foldl_matrixMutation_reverse]

/-- **The matrix on the inner vertices after the run.** -/
theorem exchange {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S' F' E'}
    {C : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m) → Prop}
    {ks : List (InnerVertex T.side m)} {σ : InnerVertex T'.side m ≃ InnerVertex T.side m}
    (h : IsSeedRunWith T.side T'.side m C ks σ) (a b : InnerVertex T'.side m) :
    ks.foldl (matrixMutation id) (mTriangulationExchange T m) (σ a) (σ b) =
      mTriangulationExchange T' m a b := by
  classical
  obtain ⟨τ, -, hτ, hε⟩ := h
  rw [← foldl_matrixMutation_injective (e := fun v : InnerVertex T.side m => v.1)
    (fun v w h => Subtype.ext h) ks (η := vertexExchange T.side m)
    (fun c d => (congrFun (congrFun (mTriangulationExchange_eq_submatrix T) c) d).symm),
    ← hτ, ← hτ, hε _ _ (.inl (val_mem_innerVertices a)), mTriangulationExchange_eq_submatrix,
    Matrix.submatrix_apply]

end IsSeedRunWith

/-- **The same gluing up to names and turns** is the empty run between whole seeds. -/
theorem SideIso.isSeedRun (e : SideIso side side')
    {C : Quot (VertexGlued side m) ≃ Quot (VertexGlued side' m) → Prop} (hC : C e.vertexEquiv) :
    IsSeedRunWith side' side m C [] e.innerVertexEquiv := by
  classical
  exact ⟨e.vertexEquiv, hC, fun _ => rfl, fun a b _ => e.vertexExchange_eq a b⟩

end GarsideBaxter.DonaldsonThomas

/-
The module of a resolution of a crossing with the rungs in the other order.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageSweep
import Canon.Lemmas.FoamCategories.Comparison.StageStepUnit
import Canon.Lemmas.FoamCategories.Comparison.CrossingRowMaps
import Canon.Lemmas.FoamCategories.Comparison.LayerLadders
import Canon.Lemmas.FoamCategories.CrossingLine.SquareFoams

/-!
# The rungs of a resolution in the other order

A resolution of a crossing read from left to right instead of from right to left has its rungs in
the other order.  Both are swept by the thick words of the two orders of the blocks of two uprights
at a weight where the square switch has one term, so their modules are isomorphic over the
corners.

* `FoamCat.MarkedWeb.atEnds`: a web with its boundary at other places.
* `FoamCat.exists_wordModuleEquiv`: the module of a web read by a word.
* `FoamCat.mirrorState`, `FoamCat.mirrorCorner`: the resolution read from left to right.
* `FoamCat.exists_squareModuleEquiv`: **the isomorphism of modules**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory

namespace MarkedWeb

variable {B B' : Type} {col : B → ℕ} {col' : B' → ℕ}

/-- A web with its boundary moved along an equivalence that keeps colours. -/
def atEnds (W : MarkedWeb B col) (φ : B ≃ B') (hφ : ∀ b, col' (φ b) = col b) :
    MarkedWeb B' col' where
  Inner := W.Inner
  fintypeInner := W.fintypeInner
  colInner := W.colInner
  numVertices := W.numVertices
  outs v := (W.outs v).map (Sum.map φ id)
  ins v := (W.ins v).map (Sum.map φ id)
  outs_ne_nil v := fun e => W.outs_ne_nil v (List.map_eq_nil_iff.1 e)
  ins_ne_nil v := fun e => W.ins_ne_nil v (List.map_eq_nil_iff.1 e)
  balanced v := by
    have e : ∀ l : List (B ⊕ W.Inner), ((l.map (Sum.map φ id)).map (Sum.elim col' W.colInner)) =
        l.map (Sum.elim col W.colInner) := fun l => by
      rw [List.map_map]
      exact List.map_congr_left fun s _ => by rcases s with b | s <;> simp [hφ]
    rw [e, e]
    exact W.balanced v
  outs_nodup := by
    have := W.outs_nodup.map (Function.Injective.sumMap φ.injective Function.injective_id)
    rwa [List.map_flatten, List.map_ofFn] at this
  ins_nodup := by
    have := W.ins_nodup.map (Function.Injective.sumMap φ.injective Function.injective_id)
    rwa [List.map_flatten, List.map_ofFn] at this
  inner_mem s := by
    have := W.inner_mem s
    simp only [List.mem_flatten, List.mem_ofFn] at this ⊢
    obtain ⟨⟨_, ⟨v, rfl⟩, hv⟩, _, ⟨u, rfl⟩, hu⟩ := this
    exact ⟨⟨_, ⟨v, rfl⟩, List.mem_map.2 ⟨_, hv, rfl⟩⟩, _, ⟨u, rfl⟩, List.mem_map.2 ⟨_, hu, rfl⟩⟩
  boundary_mem b := by
    obtain ⟨b, rfl⟩ := φ.surjective b
    have e : ∀ f : Fin W.numVertices → List (B ⊕ W.Inner),
        Sum.inl (φ b) ∈ (List.ofFn fun v => (f v).map (Sum.map φ id)).flatten ↔
          Sum.inl b ∈ (List.ofFn f).flatten := fun f => by
      rw [show (List.ofFn fun v => (f v).map (Sum.map φ id)) =
        (List.ofFn f).map (List.map (Sum.map φ id)) from (List.map_ofFn ..).symm,
        ← List.map_flatten, show (Sum.inl (φ b) : B' ⊕ W.Inner) = Sum.map φ id (Sum.inl b) from rfl,
        List.mem_map_of_injective (Function.Injective.sumMap φ.injective Function.injective_id)]
    rw [e, e]
    exact W.boundary_mem b

variable {W : MarkedWeb B col} {φ : B ≃ B'} (hφ : ∀ b, col' (φ b) = col b)

/-- Segments keep their colours. -/
theorem colour_atEnds (s : B ⊕ W.Inner) :
    (W.atEnds φ hφ).colour (Sum.map φ id s) = W.colour s := by
  rcases s with b | s
  · exact hφ b
  · rfl

/-- The segments of the web with its boundary moved, read back. -/
theorem colour_atEnds_symm (s : B' ⊕ (W.atEnds φ hφ).Inner) :
    W.colour (Sum.map φ.symm id s) = (W.atEnds φ hφ).colour s := by
  rcases s with b | s
  · exact ((hφ (φ.symm b)).symm.trans (congrArg col' (φ.apply_symm_apply b)))
  · rfl

omit hφ in
/-- A list moved along an equivalence and back. -/
theorem map_atEnds_symm (φ : B ≃ B') (L : List (B ⊕ W.Inner)) :
    (L.map (Sum.map φ id)).map (Sum.map φ.symm id) = L := by
  rw [List.map_map]
  refine Eq.trans (List.map_congr_left fun s _ => ?_) (List.map_id L)
  rcases s with b | s <;> simp

variable (k : Type) [CommRing k]

/-- The rows of a web go to the ideal of those of its image. -/
theorem renameHom_mem_of_vertices {B₁ : Type} {col₁ : B₁ → ℕ} {W₁ : MarkedWeb B₁ col₁}
    (f : B ⊕ W.Inner → B₁ ⊕ W₁.Inner) (hf : ∀ s, W₁.colour (f s) = W.colour s)
    (h : ∀ v, ∃ v₁, W₁.outs v₁ = (W.outs v).map f ∧ W₁.ins v₁ = (W.ins v).map f)
    {P : MvPolynomial W.Var k} (hP : P ∈ Ideal.span (Set.range (W.rowRight k))) :
    renameHom k f hf P ∈ Ideal.span (Set.range (W₁.rowRight k)) := by
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (W₁.rowRight k)))
  have h₁ := (W₁.map_rowRight_eq_zero_iff k π).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have h₂ := (W.map_rowRight_eq_zero_iff k (π.comp (renameHom k f hf).toRingHom)).2 fun v => by
    obtain ⟨v₁, ho, hi⟩ := h v
    rw [← Polynomial.map_map, ← Polynomial.map_map, map_unionPoly_renameHom,
      map_unionPoly_renameHom, ← ho, ← hi]
    exact h₁ v₁
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact h₂ r
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul x y _ hy => simp [hy]

/-- Moving the boundary there and back. -/
theorem renameHom_atEnds_symm (P : MvPolynomial W.Var k) :
    renameHom k (W := W.atEnds φ hφ) (W' := W) (Sum.map φ.symm id) (colour_atEnds_symm hφ)
      (renameHom k (W' := W.atEnds φ hφ) (Sum.map φ id) (colour_atEnds hφ) P) = P := by
  unfold renameHom
  rw [rename_rename]
  refine Eq.trans (congrArg (fun g => rename g P) (funext fun v => ?_)) (rename_id_apply P)
  have e : Sum.map φ.symm id (Sum.map φ id v.1) = v.1 := by
    rcases v.1 with b | s <;> simp
  exact Sigma.ext e ((Fin.heq_ext_iff (congrArg W.colour e)).2 rfl)

/-- Moving the boundary back and there. -/
theorem renameHom_atEnds (P : MvPolynomial (W.atEnds φ hφ).Var k) :
    renameHom k (W' := W.atEnds φ hφ) (Sum.map φ id) (colour_atEnds hφ)
      (renameHom k (W := W.atEnds φ hφ) (W' := W) (Sum.map φ.symm id) (colour_atEnds_symm hφ) P) =
      P := by
  unfold renameHom
  rw [rename_rename]
  refine Eq.trans (congrArg (fun g => rename g P) (funext fun v => ?_)) (rename_id_apply P)
  have e : Sum.map φ id (Sum.map φ.symm id v.1) = v.1 := by
    rcases v.1 with b | s <;> simp
  exact Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).2 rfl)

end MarkedWeb

variable {k : Type} [Field k] [CharZero k] {N M : ℕ} {w : List WebStep} {l l' : List ℕ} {B : Type}
  {col : B → ℕ}

/-- **The module of a web read by a word**, over the boundary. -/
theorem exists_wordModuleEquiv (h : wordAct (webAct M) w (some l) = some l')
    (W : MarkedWeb B col) (φ : B ≃ Fin l.length ⊕ Fin l'.length)
    (hφ : ∀ b, endColour l l' (φ b) = col b)
    (e : MarkedWeb.SegmentEquiv (wordWeb h) (W.atEnds φ hφ)) :
    ∃ E : (MvPolynomial W.Var k ⧸ Ideal.span (Set.range (W.rowRight k))) ≃+
        (wordStabilisation h k N).Quot,
      ∀ p x, E (Ideal.Quotient.mk _ (W.boundaryInclusion k p * x)) =
        ColouredKR.boundaryAt k φ hφ p • E (Ideal.Quotient.mk _ x) := by
  let σ : MvPolynomial W.Var k →ₐ[k] MvPolynomial (wordWeb h).Var k :=
    (e.invMap.polyMap k).comp
      (MarkedWeb.renameHom k (W' := W.atEnds φ hφ) (Sum.map φ id) (MarkedWeb.colour_atEnds hφ))
  let π : MvPolynomial (wordWeb h).Var k →ₐ[k] MvPolynomial W.Var k :=
    (MarkedWeb.renameHom k (W := W.atEnds φ hφ) (W' := W) (Sum.map φ.symm id)
      (MarkedWeb.colour_atEnds_symm hφ)).comp (e.toMap.polyMap k)
  have hσ : ∀ {P}, P ∈ Ideal.span (Set.range (W.rowRight k)) →
      σ P ∈ Ideal.span (Set.range ((wordWeb h).rowRight k)) := fun hP =>
    e.invMap.polyMap_mem (MarkedWeb.renameHom_mem_of_vertices k (W₁ := W.atEnds φ hφ)
      (Sum.map φ id) (MarkedWeb.colour_atEnds hφ) (fun v => ⟨v, rfl, rfl⟩) hP)
  have hback : ∀ v : Fin (W.atEnds φ hφ).numVertices,
      ∃ v₁ : Fin W.numVertices, W.outs v₁ = ((W.atEnds φ hφ).outs v).map (Sum.map φ.symm id) ∧
        W.ins v₁ = ((W.atEnds φ hφ).ins v).map (Sum.map φ.symm id) := fun v =>
    ⟨v, (MarkedWeb.map_atEnds_symm φ _).symm, (MarkedWeb.map_atEnds_symm φ _).symm⟩
  have hπ : ∀ {P : MvPolynomial (wordWeb h).Var k},
      P ∈ Ideal.span (Set.range ((wordWeb h).rowRight k)) →
      π P ∈ Ideal.span (Set.range (W.rowRight k)) := fun {P} hP => by
    exact MarkedWeb.renameHom_mem_of_vertices k (W := W.atEnds φ hφ) (W₁ := W)
      (Sum.map φ.symm id) (MarkedWeb.colour_atEnds_symm hφ) hback (e.toMap.polyMap_mem hP)
  have hσπ : ∀ Q, σ (π Q) - Q ∈ Ideal.span (Set.range ((wordWeb h).rowRight k)) := fun Q => by
    simpa [σ, π, MarkedWeb.renameHom_atEnds hφ k] using e.polyMap_sub_mem Q
  have hπσ : ∀ P, π (σ P) - P ∈ Ideal.span (Set.range (W.rowRight k)) := fun P => by
    have h₁ := MarkedWeb.renameHom_mem_of_vertices k (W₁ := W) (Sum.map φ.symm id)
      (MarkedWeb.colour_atEnds_symm hφ) hback (e.symm.polyMap_sub_mem
        (MarkedWeb.renameHom k (W' := W.atEnds φ hφ) (Sum.map φ id)
          (MarkedWeb.colour_atEnds hφ) P))
    rw [map_sub, MarkedWeb.renameHom_atEnds_symm] at h₁
    exact h₁
  let c : MvPolynomial W.Var k →+ (wordStabilisation h k N).Quot :=
    AddMonoidHom.mk' (fun P => bimoduleClass h N (σ P)) fun P Q => by
      rw [map_add, bimoduleClass_add]
  have hc : ∀ P, c P = 0 ↔ P ∈ Ideal.span (Set.range (W.rowRight k)) := fun P => by
    refine ⟨fun e₀ => ?_, fun hP => (Submodule.Quotient.mk_eq_zero _).2 (hσ hP)⟩
    have h₁ : σ P ∈ Ideal.span (Set.range ((wordWeb h).rowRight k)) :=
      (Submodule.Quotient.mk_eq_zero _).1 e₀
    simpa using sub_mem (hπ h₁) (hπσ P)
  let f : (MvPolynomial W.Var k ⧸ Ideal.span (Set.range (W.rowRight k))) →+
      (wordStabilisation h k N).Quot :=
    QuotientAddGroup.lift (Ideal.span (Set.range (W.rowRight k))).toAddSubgroup c
      fun P hP => (hc P).2 hP
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun q hq => ?_, fun y => ?_⟩
    · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hc P).1 hq)
    · obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Ideal.Quotient.mk _ (π Q), (Submodule.Quotient.eq _).2 (hσπ Q)⟩
  refine ⟨AddEquiv.ofBijective f hf, fun p x => ?_⟩
  show bimoduleClass h N (σ (W.boundaryInclusion k p * x)) =
    ColouredKR.boundaryAt k φ hφ p • bimoduleClass h N (σ x)
  rw [← bimoduleClass_boundaryInclusion_mul, map_mul]
  refine congrArg (fun r => bimoduleClass h N (r * σ x)) ?_
  have e₁ : MarkedWeb.renameHom k (W' := W.atEnds φ hφ) (Sum.map φ id)
      (MarkedWeb.colour_atEnds hφ) (W.boundaryInclusion k p) =
      (W.atEnds φ hφ).boundaryInclusion k (ColouredKR.boundaryAt k φ hφ p) := by
    unfold MarkedWeb.renameHom MarkedWeb.boundaryInclusion ColouredKR.boundaryAt
    rw [rename_rename, rename_rename]
    rfl
  rw [AlgHom.comp_apply, e₁, e.invMap.polyMap_boundaryInclusion]

namespace MarkedWeb.Sweep

variable {B : Type} {col : B → ℕ} {G : MarkedWeb B col}
  {Λ₀ P S : List (B ⊕ G.Inner)} {vs : List (Fin G.numVertices)} {w : List WebStep} {L : List ℕ}

/-- A sweep passes the four vertices of a resolution read from left to right. -/
theorem crossing_mirror {c₀ c₁ c₂ c₃ s₀ s₁ s₂ s₃ : B ⊕ G.Inner}
    {v₀ v₁ v₂ v₃ : Fin G.numVertices}
    (h : G.Sweep Λ₀ vs w (P ++ [c₀, c₁] ++ S))
    (hc₀ : G.colour c₀ ≠ 0) (hc₁ : G.colour c₁ ≠ 0) (hc₂ : G.colour c₂ ≠ 0)
    (hc₃ : G.colour c₃ ≠ 0) (hs₁ : G.colour s₁ ≠ 0)
    (ho₀ : G.outs v₀ = [s₁]) (hi₀ : G.ins v₀ = [c₀, s₀])
    (ho₁ : G.outs v₁ = [s₀, s₂]) (hi₁ : G.ins v₁ = [c₁])
    (ho₂ : G.outs v₂ = [c₂, s₃]) (hi₂ : G.ins v₂ = [s₁])
    (ho₃ : G.outs v₃ = [c₃]) (hi₃ : G.ins v₃ = [s₃, s₂])
    (hL : (eraseZeros L).length = P.length) :
    G.Sweep Λ₀ (v₃ :: v₂ :: v₀ :: v₁ :: vs)
      (fRung L (G.colour c₂) (G.colour s₂) (G.colour s₃) ++
        eRung L (G.colour c₀) (G.colour s₂) (G.colour s₀) ++ w) (P ++ [c₂, c₃] ++ S) := by
  have hL' : ∀ {c}, G.colour c ≠ 0 →
      (eraseZeros (L ++ [G.colour c])).length = (P ++ [c]).length := fun {c} hc => by
    rw [eraseZeros_append, List.length_append, List.length_append, hL]
    simp [eraseZeros, hc]
  have h₁ : G.Sweep Λ₀ (v₁ :: vs) (splitWord (L ++ [G.colour c₀]) (G.colour s₀) (G.colour s₂) ++ w)
      (P ++ [c₀] ++ G.live [s₀, s₂] ++ S) :=
    (show G.Sweep Λ₀ vs w ((P ++ [c₀]) ++ c₁ :: S) by simpa using h).splitLive
      (List.Perm.of_eq ho₁) hc₁ hi₁ (hL' hc₀)
  rw [show P ++ [c₀] ++ G.live [s₀, s₂] ++ S = P ++ G.live [c₀, s₀] ++ (G.live [s₂] ++ S) by
    rw [live_pair s₀, live_pair c₀, live_singleton hc₀]
    simp] at h₁
  have h₂ := h₁.mergeLive ho₀ hs₁ (List.Perm.of_eq hi₀) hL
  have h₃ := h₂.splitLive (List.Perm.of_eq ho₂) hs₁ hi₂ hL
  rw [show P ++ G.live [c₂, s₃] ++ (G.live [s₂] ++ S) =
      (P ++ [c₂]) ++ G.live [s₃, s₂] ++ S by
    rw [live_pair s₃, live_pair c₂, live_singleton hc₂]
    simp] at h₃
  have h₄ := h₃.mergeLive ho₃ hc₃ (List.Perm.of_eq hi₃) (hL' hc₂)
  simpa [eRung, fRung, List.append_assoc] using h₄

end MarkedWeb.Sweep

variable {a b : ℕ}

/-- The state of a resolution read from left to right: its upper rung. -/
def mirrorState (t : CrossingState a b) : CrossingState b a :=
  ⟨⟨a + t.1 - b, by have := t.2; have := t.1.isLt; omega⟩, by
    have := t.2
    have := t.1.isLt
    show a ≤ b + (a + t.1 - b)
    omega⟩

/-- The corners read from left to right. -/
def mirrorCorner : Fin 4 → Fin 4 :=
  ![1, 0, 3, 2]

/-- The corners read from left to right have their colours. -/
theorem cornerColour_mirrorCorner (a b : ℕ) (i : Fin 4) :
    cornerColour b a (mirrorCorner i) = cornerColour a b i := by
  fin_cases i <;> rfl

/-- The labels of the ends of the two orders. -/
abbrev squareEnds (a b : ℕ) : Fin [b, a].length ⊕ Fin [a, b].length → ℕ :=
  endColour [b, a] [a, b]

/-- The corners among the ends, the bottom left one on the right. -/
def cornerPlace (a b : ℕ) : Fin 4 ≃ Fin [b, a].length ⊕ Fin [a, b].length where
  toFun := ![.inl (1 : Fin 2), .inl (0 : Fin 2), .inr (1 : Fin 2), .inr (0 : Fin 2)]
  invFun := Sum.elim ![1, 0] ![3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with x | x <;> change Fin 2 at x <;> fin_cases x <;> rfl

/-- The corners read from left to right among the ends. -/
def mirrorPlace (a b : ℕ) : Fin 4 ≃ Fin [b, a].length ⊕ Fin [a, b].length where
  toFun := ![.inl (0 : Fin 2), .inl (1 : Fin 2), .inr (0 : Fin 2), .inr (1 : Fin 2)]
  invFun := Sum.elim ![0, 1] ![2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with x | x <;> change Fin 2 at x <;> fin_cases x <;> rfl

/-- The corners among the ends keep their colours. -/
theorem squareEnds_cornerPlace (a b : ℕ) (i : Fin 4) :
    squareEnds a b (cornerPlace a b i) = cornerColour a b i := by
  fin_cases i <;> rfl

/-- The corners read from left to right keep their colours among the ends. -/
theorem squareEnds_mirrorPlace (a b : ℕ) (i : Fin 4) :
    squareEnds a b (mirrorPlace a b i) = cornerColour b a i := by
  fin_cases i <;> rfl

/-- A sweep through all four vertices from the sources to the targets reads a web by its word. -/
theorem nonempty_segmentEquiv_of_sweep {M : ℕ} {w : List WebStep} (ha : 0 < a) (hb : 0 < b)
    {W : MarkedWeb (Fin [b, a].length ⊕ Fin [a, b].length) (squareEnds a b)}
    {vs : List (Fin W.numVertices)}
    (hs : W.Sweep [Sum.inl (Sum.inl (0 : Fin 2)), Sum.inl (Sum.inl (1 : Fin 2))] vs w
      [Sum.inl (Sum.inr (0 : Fin 2)), Sum.inl (Sum.inr (1 : Fin 2))])
    (hnd : vs.Nodup) (hmem : ∀ v, v ∈ vs)
    (hsrc : ∀ i : Fin [b, a].length, ∀ v, Sum.inl (Sum.inl i) ∉ W.outs v)
    (hw : wordAct (webAct M) w (some [b, a]) = some [a, b]) :
    Nonempty (MarkedWeb.SegmentEquiv (wordWeb hw) W) := by
  have hl : ((List.finRange [b, a].length).map fun i => Sum.inl (Sum.inl i) :
      List ((Fin [b, a].length ⊕ Fin [a, b].length) ⊕ W.Inner)) =
      [Sum.inl (Sum.inl (0 : Fin 2)), Sum.inl (Sum.inl (1 : Fin 2))] := by
    simp [List.finRange_succ]
  have hl' : ((List.finRange [a, b].length).map fun i => Sum.inl (Sum.inr i) :
      List ((Fin [b, a].length ⊕ Fin [a, b].length) ⊕ W.Inner)) =
      [Sum.inl (Sum.inr (0 : Fin 2)), Sum.inl (Sum.inr (1 : Fin 2))] := by
    simp [List.finRange_succ]
  rw [← hl, ← hl'] at hs
  obtain ⟨levels, R, hm⟩ := hs.exists_sweepMaps (n := M) (l := [b, a])
    (Sum.inl (Sum.inl (0 : Fin 2))) hnd
    ((List.nodup_finRange _).map (Sum.inl_injective.comp Sum.inl_injective))
    (fun s hs u => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      exact hsrc i u)
    (fun s hs => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      change Fin 2 at i
      fin_cases i <;> simp [MarkedWeb.colour, endColour] <;> omega)
    (by simp [List.finRange_succ, MarkedWeb.colour, endColour]) (by simp [hw])
  exact ⟨MarkedWeb.SweepMaps.segmentEquiv hw hm hmem⟩

/-- **A resolution is the web of its rungs.** -/
theorem nonempty_segmentEquiv_resolution {M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (t : CrossingState a b)
    (hw : wordAct (webAct M)
      (eRung [] (b - t.1) b (a + t.1 - b) ++ fRung [] (b - t.1) a t.1) (some [b, a]) =
        some [a, b]) :
    Nonempty (MarkedWeb.SegmentEquiv (wordWeb hw)
      ((crossingWeb a b t).atEnds (cornerPlace a b) (squareEnds_cornerPlace a b))) := by
  let G := (crossingWeb a b t).atEnds (cornerPlace a b) (squareEnds_cornerPlace a b)
  let s : Fin 4 → (Fin [b, a].length ⊕ Fin [a, b].length) ⊕ G.Inner := fun i =>
    Sum.map id id (Sum.inr i)
  let c : Fin 4 → (Fin [b, a].length ⊕ Fin [a, b].length) ⊕ G.Inner := fun i =>
    Sum.inl (cornerPlace a b i)
  have hc : ∀ i, G.colour (c i) = cornerColour a b i := squareEnds_cornerPlace a b
  have h4 : ∀ i, G.colour (c i) ≠ 0 := fun i => by
    rw [hc]
    fin_cases i <;> simp [cornerColour] <;> omega
  have hs := (MarkedWeb.Sweep.nil (G := G) ([] ++ [c 1, c 0] ++ [])).crossing
    (c₀ := c 0) (c₁ := c 1) (c₂ := c 2) (c₃ := c 3)
    (s₀ := s 0) (s₁ := s 1) (s₂ := s 2) (s₃ := s 3)
    (v₀ := (0 : Fin 4)) (v₁ := (1 : Fin 4)) (v₂ := (2 : Fin 4)) (v₃ := (3 : Fin 4))
    (h4 _) (h4 _) (h4 _) (h4 _) (show a + (t.1 : ℕ) ≠ 0 by omega)
    rfl rfl rfl rfl rfl rfl rfl rfl (L := []) rfl
  simp only [List.append_nil, List.nil_append] at hs
  refine nonempty_segmentEquiv_of_sweep ha hb hs (by decide : [(3 : Fin 4), 2, 0, 1].Nodup)
    (by decide : ∀ v : Fin 4, v ∈ [(3 : Fin 4), 2, 0, 1]) (fun i v => ?_) hw
  change Fin 2 at i
  change Fin 4 at v
  fin_cases i <;> fin_cases v <;> rintro (_ | ⟨_, (_ | ⟨_, ⟨⟩⟩)⟩)

/-- **A resolution read from left to right is the web of its rungs in the other order.** -/
theorem nonempty_segmentEquiv_mirror {M : ℕ} (ha : 0 < a) (hb : 0 < b) (t : CrossingState b a)
    (hw : wordAct (webAct M)
      (fRung [] a (a - t.1) (b + t.1 - a) ++ eRung [] b (a - t.1) t.1) (some [b, a]) =
        some [a, b]) :
    Nonempty (MarkedWeb.SegmentEquiv (wordWeb hw)
      ((crossingWeb b a t).atEnds (mirrorPlace a b) (squareEnds_mirrorPlace a b))) := by
  let G := (crossingWeb b a t).atEnds (mirrorPlace a b) (squareEnds_mirrorPlace a b)
  let s : Fin 4 → (Fin [b, a].length ⊕ Fin [a, b].length) ⊕ G.Inner := fun i =>
    Sum.map id id (Sum.inr i)
  let c : Fin 4 → (Fin [b, a].length ⊕ Fin [a, b].length) ⊕ G.Inner := fun i =>
    Sum.inl (mirrorPlace a b i)
  have hc : ∀ i, G.colour (c i) = cornerColour b a i := squareEnds_mirrorPlace a b
  have h4 : ∀ i, G.colour (c i) ≠ 0 := fun i => by
    rw [hc]
    fin_cases i <;> simp [cornerColour] <;> omega
  have hs := (MarkedWeb.Sweep.nil (G := G) ([] ++ [c 0, c 1] ++ [])).crossing_mirror
    (c₀ := c 0) (c₁ := c 1) (c₂ := c 2) (c₃ := c 3)
    (s₀ := s 0) (s₁ := s 1) (s₂ := s 2) (s₃ := s 3)
    (v₀ := (0 : Fin 4)) (v₁ := (1 : Fin 4)) (v₂ := (2 : Fin 4)) (v₃ := (3 : Fin 4))
    (h4 _) (h4 _) (h4 _) (h4 _) (show b + (t.1 : ℕ) ≠ 0 by omega)
    rfl rfl rfl rfl rfl rfl rfl rfl (L := []) rfl
  simp only [List.append_nil, List.nil_append] at hs
  refine nonempty_segmentEquiv_of_sweep ha hb hs (by decide : [(3 : Fin 4), 2, 0, 1].Nodup)
    (by decide : ∀ v : Fin 4, v ∈ [(3 : Fin 4), 2, 0, 1]) (fun i v => ?_) hw
  change Fin 2 at i
  change Fin 4 at v
  fin_cases i <;> fin_cases v <;> rintro (_ | ⟨_, (_ | ⟨_, ⟨⟩⟩)⟩)

/-- **The module of a resolution is that of the resolution with its rungs in the other order**,
linearly over the corners. -/
theorem exists_squareModuleEquiv (ha : 0 < a) (hb : 0 < b) (t : CrossingState a b) :
    ∃ e : (MvPolynomial (crossingWeb a b t).Var k ⧸
          Ideal.span (Set.range ((crossingWeb a b t).rowRight k))) ≃+
        (MvPolynomial (crossingWeb b a (mirrorState t)).Var k ⧸
          Ideal.span (Set.range ((crossingWeb b a (mirrorState t)).rowRight k))),
      ∀ p x, e (Ideal.Quotient.mk _ ((crossingWeb a b t).boundaryInclusion k p * x)) =
        Ideal.Quotient.mk _ ((crossingWeb b a (mirrorState t)).boundaryInclusion k
            (ColouredKR.boundaryAt k mirrorCorner (cornerColour_mirrorCorner a b) p)) *
          e (Ideal.Quotient.mk _ x) := by
  have h₁ : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  have h₂ := t.2
  obtain ⟨K, _, _, z, hz⟩ := exists_algebraicIndependent_pigments k (a + b)
  have hlen : [b, a].length = 2 := rfl
  have hle : ∀ d ∈ [b, a], d ≤ a + b := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  have hF : wordLabels (a + b) [(-1, 0, (t.1 : ℕ))] [b, a] =
      some [b - t.1, a + t.1] := by
    rw [wordLabels_cons, wordLabels_nil, Option.bind_some]
    exact rungLabels_F [] [] b a t.1 h₁ (by omega)
  have hA : wordLabels (a + b) [(1, 0, a + t.1 - b), (-1, 0, (t.1 : ℕ))] [b, a] = some [a, b] := by
    rw [wordLabels_cons, hF, Option.bind_some]
    refine (rungLabels_E [] [] _ _ _ (by omega) (by omega)).trans ?_
    simp only [List.nil_append, Option.some.injEq, List.cons.injEq, and_true]
    omega
  have hE : wordLabels (a + b) [(1, 0, a + t.1 - b)] [b, a] =
      some [a + t.1, b - t.1] := by
    rw [wordLabels_cons, wordLabels_nil, Option.bind_some]
    refine (rungLabels_E [] [] b a _ (by omega) (by omega)).trans ?_
    simp only [List.nil_append, Option.some.injEq, List.cons.injEq, and_true]
    omega
  have hB : wordLabels (a + b) [(-1, 0, (t.1 : ℕ)), (1, 0, a + t.1 - b)] [b, a] = some [a, b] := by
    rw [wordLabels_cons, hE, Option.bind_some]
    refine (rungLabels_F [] [] _ _ _ (by omega) (by omega)).trans ?_
    simp only [List.nil_append, Option.some.injEq, List.cons.injEq, and_true]
    omega
  have eA : nodeWord 2 [(1, 0, a + t.1 - b), (-1, 0, (t.1 : ℕ))] =
      twoBlock 1 ⟨0, Nat.one_pos⟩ (a + t.1 - b) t.1 := by simp [nodeWord, twoBlock]
  have eB : nodeWord 2 [(-1, 0, (t.1 : ℕ)), (1, 0, a + t.1 - b)] =
      twoBlock (-1) ⟨0, Nat.one_pos⟩ t.1 (a + t.1 - b) := by simp [nodeWord, twoBlock]
  have hboundA := (wordBounded_nodeWord (m := 2) le_rfl hlen hle hA).1
  have hboundB := (wordBounded_nodeWord (m := 2) le_rfl hlen hle hB).1
  rw [eA] at hboundA
  rw [eB] at hboundB
  have up : ∀ x y r, thickWord (nodeWord 2 [(1, 0, r)]) (labelsWeight 2 [x, y]) =
      eRung [] x (y - r) r := fun x y r => thickWord_letter_up [] [] x y r rfl
  have down : ∀ x y r, thickWord (nodeWord 2 [(-1, 0, r)]) (labelsWeight 2 [x, y]) =
      fRung [] (x - r) y r := fun x y r => thickWord_letter_down [] [] x y r rfl
  have eWA : thickWord (twoBlock 1 ⟨0, Nat.one_pos⟩ (a + t.1 - b) t.1) (labelsWeight 2 [b, a]) =
      eRung [] (b - t.1) b (a + t.1 - b) ++ fRung [] (b - t.1) a t.1 := by
    rw [← eA, ← List.singleton_append, thickWord_nodeWord_append hlen hF, up, down,
      show a + t.1 - (a + t.1 - b) = b by omega]
  have eWB : thickWord (twoBlock (-1) ⟨0, Nat.one_pos⟩ t.1 (a + t.1 - b)) (labelsWeight 2 [b, a]) =
      fRung [] a (b - t.1) t.1 ++ eRung [] b (b - t.1) (a + t.1 - b) := by
    rw [← eB, ← List.singleton_append, thickWord_nodeWord_append hlen hE, down, up,
      show a - (a + t.1 - b) = b - t.1 by omega, Nat.add_sub_cancel]
  have hwA : wordAct (webAct (a + b))
      (eRung [] (b - t.1) b (a + t.1 - b) ++ fRung [] (b - t.1) a t.1)
      (some [b, a]) = some [a, b] := by
    have f := wordAct_fRung (n := a + b) [] (b - t.1) a t.1 [] (by omega)
    have g := wordAct_eRung (n := a + b) [] (b - t.1) b (a + t.1 - b) [] (by omega)
    rw [show b - (t.1 : ℕ) + t.1 = b by omega] at f
    rw [show a + t.1 - b + b = (t.1 : ℕ) + a by omega,
      show b - (t.1 : ℕ) + (a + t.1 - b) = a by omega] at g
    rw [show eraseZeros ([] ++ [b, a] ++ []) = [b, a] by simp [eraseZeros]; omega] at f
    rw [show eraseZeros ([] ++ [a, b] ++ []) = [a, b] by simp [eraseZeros]; omega] at g
    rw [wordAct_append, f, g]
  have hwB : wordAct (webAct (a + b))
      (fRung [] a (b - t.1) t.1 ++ eRung [] b (b - t.1) (a + t.1 - b))
      (some [b, a]) = some [a, b] := by
    have f := wordAct_fRung (n := a + b) [] a (b - t.1) t.1 [] (by omega)
    have g := wordAct_eRung (n := a + b) [] b (b - t.1) (a + t.1 - b) [] (by omega)
    rw [show a + t.1 - b + (b - t.1) = a by omega,
      show b + (a + t.1 - b) = a + t.1 by omega] at g
    rw [show (t.1 : ℕ) + (b - t.1) = b by omega] at f
    rw [show eraseZeros ([] ++ [a, b] ++ []) = [a, b] by simp [eraseZeros]; omega] at f
    rw [show eraseZeros ([] ++ [b, a] ++ []) = [b, a] by simp [eraseZeros]; omega] at g
    rw [wordAct_append, g, f]
  obtain ⟨eA'⟩ := nonempty_segmentEquiv_resolution ha hb t hwA
  have es : a - (mirrorState t).1.1 = b - t.1 ∧ b + (mirrorState t).1.1 - a = t.1 :=
    ⟨show a - (a + t.1 - b) = b - t.1 by omega, show b + (a + t.1 - b) - a = t.1 by omega⟩
  have hwB' : wordAct (webAct (a + b)) (fRung [] a (a - (mirrorState t).1.1)
      (b + (mirrorState t).1.1 - a) ++ eRung [] b (a - (mirrorState t).1.1) (mirrorState t).1.1)
      (some [b, a]) = some [a, b] := by
    rw [es.1, es.2]
    exact hwB
  obtain ⟨eB'⟩ := nonempty_segmentEquiv_mirror ha hb (mirrorState t) hwB'
  obtain ⟨E₁, hE₁⟩ := exists_wordModuleEquiv (k := k) (N := 0) hwA _ _ _ eA'
  obtain ⟨E₂, hE₂⟩ := exists_wordModuleEquiv (k := k) (N := 0) hwB' _ _ _ eB'
  obtain ⟨E⟩ : Nonempty ((wordStabilisation hwA k 0).Quot
      ≃ₗ[MvPolynomial (Σ e, Fin (squareEnds a b e)) k] (wordStabilisation hwB' k 0).Quot) := by
    have hlam : weightLabels (a + b) (labelsWeight 2 [b, a]) = some [b, a] := by
      have hb0 := (wordBounded_nodeWord (m := 2) (n := a + b) le_rfl (w := []) hlen hle rfl).1
      rw [weightLabels, if_pos (show IsBounded (a + b) (labelsWeight 2 [b, a]) from hb0),
        labels_labelsWeight hlen]
      simp [eraseZeros]
      omega
    have hco : (QuantumGroup.ReductiveDatum.gl 2).coroot ⟨0, Nat.one_pos⟩ (labelsWeight 2 [b, a]) =
        ((t.1 : ℕ) : ℤ) - (a + t.1 - b : ℕ) := by
      rw [coroot_apply_gl _ _ (x := (0 : Fin 2)) (y := (1 : Fin 2)) rfl rfl]
      simp [labelsWeight]
      omega
    generalize hX : eRung [] (b - t.1) b (a + t.1 - b) ++ fRung [] (b - t.1) a t.1 = X at hwA
    generalize hY : fRung [] a (a - (mirrorState t).1.1) (b + (mirrorState t).1.1 - a) ++
      eRung [] b (a - (mirrorState t).1.1) (mirrorState t).1.1 = Y at hwB'
    rw [es.1, es.2] at hY
    rw [← eWA] at hX
    change fRung [] a (b - t.1) t.1 ++ eRung [] b (b - t.1) (a + t.1 - b) = Y at hY
    rw [← eWB] at hY
    subst hX hY
    exact nonempty_quotEquiv_square (k := k) hco hboundA hboundB hlam hwA hwB' hz
      (by simp; omega) 0
  refine ⟨(E₁.trans E.toAddEquiv).trans E₂.symm, fun p x => ?_⟩
  simp only [AddEquiv.trans_apply, hE₁]
  apply E₂.injective
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (E₂.symm (E.toAddEquiv (E₁ (Ideal.Quotient.mk _ x))))
  rw [← hy, ← map_mul, hE₂, hy, AddEquiv.apply_symm_apply]
  refine (E.map_smul _ _).trans (congrArg (· • E (E₁ (Ideal.Quotient.mk _ x))) ?_)
  unfold ColouredKR.boundaryAt
  rw [rename_rename]
  refine congrArg (fun g => rename g p) (funext fun v => ?_)
  have e : mirrorPlace a b (mirrorCorner v.1) = cornerPlace a b v.1 := by
    generalize v.1 = i
    fin_cases i <;> rfl
  exact (Sigma.ext e ((Fin.heq_ext_iff (congrArg (squareEnds a b) e)).2 rfl)).symm

end FoamCat

end

import Canon.Lemmas.FactorizationHomology.Finitary
import Canon.Published2.LittleDiscs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The operations of the little discs operad form a topological category

The composition of the operations of the little discs operad, with frames in a topological group of
isometries, is associative, has units and is continuous.  Where an operation sends the discs, to the
base point or to a disc of the target, is locally constant.
-/

namespace Published2.LittleDiscs

open Operad Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G S T U V : Type*}

namespace Operation

/-- The map of pointed sets under an operation: a disc goes to the disc in which it is embedded, or
to the base point. -/
def index (c : Operation E G S T) (s : S) : Option T :=
  (c.slot s).map Prod.fst

section Laws

variable [Group G] (ρ : G →* (E ≃ₗᵢ[ℝ] E))

theorem ofEquiv_refl_comp (c : Operation E G S T) : (ofEquiv (Equiv.refl T)).comp ρ c = c := by
  refine Operation.ext (funext fun s => ?_)
  show (c.slot s).bind _ = c.slot s
  obtain _ | ⟨t, d, g⟩ := c.slot s
  · rfl
  · simp [ofEquiv, compDisc, moveCentre, LittleDisk.comp]

theorem comp_ofEquiv_refl (c : Operation E G S T) : c.comp ρ (ofEquiv (Equiv.refl S)) = c := by
  refine Operation.ext (funext fun s => ?_)
  show (c.slot s).map _ = c.slot s
  obtain _ | ⟨t, d, g⟩ := c.slot s
  · rfl
  · simp [compDisc, moveCentre, LittleDisk.comp]

theorem comp_assoc (c'' : Operation E G U V) (c' : Operation E G T U) (c : Operation E G S T) :
    (c''.comp ρ c').comp ρ c = c''.comp ρ (c'.comp ρ c) := by
  refine Operation.ext (funext fun s => ?_)
  simp only [comp, Option.bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  rcases c'.slot x.1 with _ | y
  · rfl
  · rcases h : c''.slot y.1 with _ | z <;> simp [h, compDisc_assoc]

theorem index_comp (c' : Operation E G T U) (c : Operation E G S T) (s : S) :
    (c'.comp ρ c).index s = (c.index s).bind c'.index := by
  simp only [index, comp]
  rcases c.slot s with _ | x
  · rfl
  · simp [Function.comp_def, index]

end Laws

section Continuity

variable [TopologicalSpace G]

/-- What an operation does to a disc, as a point of a disjoint union. -/
def code (x : Option (T × LittleDisk E × G)) : Unit ⊕ (Σ _ : T, LittleDisk E × G) :=
  x.elim (Sum.inl ()) fun x => Sum.inr ⟨x.1, x.2⟩

theorem isInducing_code_slot :
    IsInducing fun (c : Operation E G S T) (s : S) => code (c.slot s) :=
  ⟨rfl⟩

theorem isLocallyConstant_index [Finite S] :
    IsLocallyConstant fun c : Operation E G S T => c.index := by
  let _ : TopologicalSpace (Option T) := ⊥
  have : DiscreteTopology (Option T) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun s => ?_)
  have h : Continuous (Sum.elim (fun _ => none) fun x => some x.1 :
      Unit ⊕ (Σ _ : T, LittleDisk E × G) → Option T) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun t =>
      (continuous_const : Continuous fun _ : LittleDisk E × G => some t)⟩
  refine (h.comp ((continuous_apply s).comp isInducing_code_slot.continuous)).congr fun c => ?_
  simp only [Function.comp_apply, code, index]
  rcases c.slot s <;> rfl

theorem continuous_moveCentre {ρ : G → (E ≃ₗᵢ[ℝ] E)}
    (hρ : Continuous fun p : G × E => ρ p.1 p.2) :
    Continuous fun p : G × LittleDisk E => moveCentre (ρ p.1) p.2 := by
  have h : Continuous fun d : LittleDisk E => (d.radius, d.centre) := continuous_induced_dom
  exact continuous_induced_rng.2 ((continuous_fst.comp (h.comp continuous_snd)).prodMk
    (hρ.comp (continuous_fst.prodMk (continuous_snd.comp (h.comp continuous_snd)))))

theorem continuous_compDisc [Mul G] [ContinuousMul G] {ρ : G → (E ≃ₗᵢ[ℝ] E)}
    (hρ : Continuous fun p : G × E => ρ p.1 p.2) :
    Continuous fun p : (LittleDisk E × G) × LittleDisk E × G => compDisc ρ p.1 p.2 := by
  have h : Continuous fun d : LittleDisk E => (d.radius, d.centre) := continuous_induced_dom
  have h₁ : Continuous fun p : LittleDisk E × LittleDisk E => p.1.comp p.2 := by
    have h₂ := continuous_fst.comp (h.comp (continuous_fst (X := LittleDisk E) (Y := LittleDisk E)))
    refine continuous_induced_rng.2 ((h₂.mul (continuous_fst.comp (h.comp continuous_snd))).prodMk
      ((h₂.smul (continuous_snd.comp (h.comp continuous_snd))).add
        (continuous_snd.comp (h.comp continuous_fst))))
  refine Continuous.prodMk (h₁.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_moveCentre hρ).comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))))) ?_
  exact (continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd)

/-- The composition of operations is continuous. -/
theorem continuous_uncurry_comp [Group G] [ContinuousMul G] {ρ : G →* (E ≃ₗᵢ[ℝ] E)}
    (hρ : Continuous fun p : G × E => ρ p.1 p.2) :
    Continuous fun p : Operation E G S T × Operation E G T U => p.2.comp ρ p.1 := by
  refine isInducing_code_slot.continuous_iff.2 (continuous_pi fun s => ?_)
  let F (p : (T → Unit ⊕ (Σ _ : U, LittleDisk E × G)) × (Unit ⊕ (Σ _ : T, LittleDisk E × G))) :
      Unit ⊕ (Σ _ : U, LittleDisk E × G) :=
    Sum.elim (fun _ => Sum.inl ()) (fun x => Sum.map id
      (fun y => (⟨y.1, compDisc ρ y.2 x.2⟩ : Σ _ : U, LittleDisk E × G)) (p.1 x.1)) p.2
  have hF : Continuous F := by
    refine ProdSumDom.continuous_prod_sum continuous_const ?_
    refine ProdSumDom.continuous_prod_sigma fun t => ?_
    have h : Continuous fun q : (LittleDisk E × G) × (Unit ⊕ (Σ _ : U, LittleDisk E × G)) =>
        (Sum.map id (fun y => (⟨y.1, compDisc ρ y.2 q.1⟩ : Σ _ : U, LittleDisk E × G)) q.2 :
          Unit ⊕ (Σ _ : U, LittleDisk E × G)) := by
      refine ProdSumDom.continuous_prod_sum
        (continuous_inl.comp continuous_snd : Continuous fun p : (LittleDisk E × G) × Unit =>
          (Sum.inl p.2 : Unit ⊕ (Σ _ : U, LittleDisk E × G))) ?_
      refine ProdSumDom.continuous_prod_sigma fun u => ?_
      exact continuous_inr.comp (continuous_sigmaMk.comp
        ((continuous_compDisc hρ).comp continuous_swap))
    exact h.comp (continuous_snd.prodMk ((continuous_apply t).comp continuous_fst))
  have hc : Continuous fun p : Operation E G S T × Operation E G T U =>
      F (fun t => code (p.2.slot t), code (p.1.slot s)) :=
    hF.comp ((isInducing_code_slot.continuous.comp continuous_snd).prodMk
      ((continuous_apply s).comp (isInducing_code_slot.continuous.comp continuous_fst)))
  refine hc.congr fun p => ?_
  show F (_, code (p.1.slot s)) = code ((p.1.slot s).bind _)
  rcases p.1.slot s with _ | x
  · rfl
  · show Sum.map _ _ (code (p.2.slot x.1)) = code ((p.2.slot x.1).map _)
    rcases p.2.slot x.1 <;> rfl

end Continuity

section Rotate

theorem rotate_ofEquiv (φ : E ≃ₗᵢ[ℝ] E) (e : S ≃ T) :
    (ofEquiv e : Operation E Unit S T).rotate φ = ofEquiv e := by
  refine Operation.ext (funext fun s => ?_)
  simp [rotate, ofEquiv, moveCentre]

theorem rotate_comp (φ : E ≃ₗᵢ[ℝ] E) (c' : Operation E Unit T U) (c : Operation E Unit S T) :
    (c'.comp 1 c).rotate φ = (c'.rotate φ).comp 1 (c.rotate φ) := by
  refine Operation.ext (funext fun s => ?_)
  rcases h : c.slot s with _ | x
  · simp [comp, rotate, h]
  · rcases h' : c'.slot x.1 with _ | y <;>
      simp [comp, rotate, h, h', compDisc, moveCentre, LittleDisk.comp]

theorem rotate_rotate (φ ψ : E ≃ₗᵢ[ℝ] E) (c : Operation E Unit S T) :
    (c.rotate φ).rotate ψ = c.rotate (ψ * φ) := by
  refine Operation.ext (funext fun s => ?_)
  simp only [rotate, Option.map_map]
  rfl

theorem rotate_one (c : Operation E Unit S T) : c.rotate 1 = c := by
  refine Operation.ext (funext fun s => ?_)
  simp only [rotate]
  rcases c.slot s <;> rfl

theorem index_rotate (φ : E ≃ₗᵢ[ℝ] E) (c : Operation E Unit S T) :
    (c.rotate φ).index = c.index := by
  funext s
  simp only [index, rotate, Option.map_map]
  rfl

theorem continuous_rotate (φ : E ≃ₗᵢ[ℝ] E) :
    Continuous fun c : Operation E Unit S T => c.rotate φ := by
  refine isInducing_code_slot.continuous_iff.2 (continuous_pi fun s => ?_)
  have h : Continuous fun d : LittleDisk E × Unit => (moveCentre φ d.1, d.2) :=
    ((continuous_moveCentre (ρ := fun _ : Unit => φ) (φ.continuous.comp continuous_snd)).comp
      (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  have h' : Continuous fun x : Unit ⊕ (Σ _ : T, LittleDisk E × Unit) =>
      (Sum.map id (fun y => (⟨y.1, moveCentre φ y.2.1, y.2.2⟩ : Σ _ : T, LittleDisk E × Unit)) x :
        Unit ⊕ (Σ _ : T, LittleDisk E × Unit)) :=
    continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk.comp h)
  refine (h'.comp ((continuous_apply s).comp isInducing_code_slot.continuous)).congr fun c => ?_
  simp only [Function.comp_apply, rotate]
  rcases c.slot s <;> rfl

end Rotate

end Operation

end Published2.LittleDiscs

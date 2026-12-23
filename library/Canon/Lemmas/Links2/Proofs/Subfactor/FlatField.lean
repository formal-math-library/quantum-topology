import Canon.Lemmas.Links2.Proofs.Subfactor.Connection
import Canon.Lemmas.Subfactor.Connection.Flat
import Canon.Published2.Paragroup.FlatField

/-!
# Flat fields between biunitary connections

A flat field of the proofs is one matrix, whose rows and columns are all vertical edges of two
connections and whose entries vanish off the pairs of parallel edges. The official flat fields have
a matrix for every two vertices. For any two connections between the same graphs without multiple
edges, the blocks of a flat field of the proofs are an official flat field, and each official one
occurs once.
-/

open Published2.Paragroup

namespace Published2.Links.SubfactorConnection

variable {K L : Subfactor.StringGraph} (γ γ' : Subfactor.Connection K L)

/-- The blocks of a matrix on the vertical edges of two connections. -/
def blocks : Matrix γ'.E γ.E ℂ →ₗ[ℂ]
    ∀ v w, Matrix ((official γ').Edge v w) ((official γ).Edge v w) ℂ where
  toFun c _ _ := c.submatrix Subtype.val Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Terms off the edges between two vertices are zero, so the sum is one over these edges. -/
theorem sum_edge {a : K.V} {c : L.V} {F : γ.E → ℂ}
    (hF : ∀ e, ¬ (γ.s e = a ∧ γ.t e = c) → F e = 0) :
    ∑ m : (official γ).Edge a c, F m.1 = ∑ e, F e :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun e he => hF e fun h => he ⟨⟨e, h⟩, rfl⟩) fun _ => rfl

/-- A matrix supported on parallel edges is flat exactly when its blocks are. -/
theorem blocks_mem_iff {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) :
    blocks γ γ' c ∈ (official γ).flatFields (official γ') ↔
      c ∈ Subfactor.Connection.Flat γ γ' := by
  have hl : ∀ (f : γ'.E) (e' : γ.E), ∑ m : (official γ).Edge (γ'.s f) (γ'.t f),
      c f m.1 * γ.W m.1 e' = ∑ e, c f e * γ.W e e' := fun f e' =>
    sum_edge γ (F := fun e => c f e * γ.W e e') fun e he => by
      rw [hc f e fun h => he ⟨h.1.symm, h.2.symm⟩, zero_mul]
  have hr : ∀ (f : γ'.E) (e' : γ.E), ∑ n : (official γ').Edge (γ.s e') (γ.t e'),
      γ'.W f n.1 * c n.1 e' = ∑ f', γ'.W f f' * c f' e' := fun f e' =>
    sum_edge γ' (F := fun f' => γ'.W f f' * c f' e') fun f' hf => by rw [hc f' e' hf, mul_zero]
  constructor
  · refine fun h => ⟨hc, Matrix.ext fun f e' => ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hadj : K.adj (γ'.s f) (γ.s e') ∧ L.adj (γ'.t f) (γ.t e')
    · exact ((hl f e').symm.trans (h (edge hadj.1) ⟨f, rfl, rfl⟩ ⟨e', rfl, rfl⟩
        (edge hadj.2))).trans (hr f e')
    · refine (Finset.sum_eq_zero fun e _ => ?_).trans (Finset.sum_eq_zero fun f' _ => ?_).symm
      · by_cases he : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
        · rw [Matrix.of_apply, γ.W_eq_zero e e' (he.1 ▸ he.2 ▸ hadj), mul_zero]
        · rw [hc f e he, zero_mul]
      · by_cases he : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
        · rw [Matrix.of_apply, γ'.W_eq_zero f f' (he.1 ▸ he.2 ▸ hadj), zero_mul]
        · rw [hc f' e' he, mul_zero]
  · rintro h a b _ _ k ⟨f, rfl, rfl⟩ ⟨e', rfl, rfl⟩ l
    exact (hl f e').trans ((Subfactor.Connection.Flat.sum_mul_W h f e').trans (hr f e').symm)

/-- **Flat fields.** The blocks of the flat fields from a connection to another one are the official
flat fields, each exactly once. -/
theorem bijOn_blocks : Set.BijOn (blocks γ γ') (Subfactor.Connection.Flat γ γ')
    ((official γ).flatFields (official γ')) := by
  classical
  refine ⟨fun c hc => (blocks_mem_iff γ γ' hc.1).2 hc, fun c hc c' hc' h => ?_, fun T hT => ?_⟩
  · ext f e
    by_cases he : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · exact congrFun₂ (congrFun₂ h (γ.s e) (γ.t e)) ⟨f, he⟩ ⟨e, rfl, rfl⟩
    · rw [hc.1 f e he, hc'.1 f e he]
  · let c : Matrix γ'.E γ.E ℂ := fun f e =>
      if h : γ'.s f = γ.s e ∧ γ'.t f = γ.t e then T (γ.s e) (γ.t e) ⟨f, h⟩ ⟨e, rfl, rfl⟩ else 0
    have hcT : blocks γ γ' c = T := by
      ext v w ⟨f, hf⟩ ⟨e, rfl, rfl⟩
      exact dif_pos hf
    exact ⟨c, (blocks_mem_iff γ γ' fun f e h => dif_neg h).1 (by rwa [hcT]), hcT⟩

end Published2.Links.SubfactorConnection

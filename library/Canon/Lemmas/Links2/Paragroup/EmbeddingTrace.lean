import Canon.Lemmas.Links2.Paragroup.ConnectionWeights
import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Published2.Paragroup.ConnectionEmbedding

/-!
# The embedding given by a connection preserves the trace

The embedding of the string algebra of `K` in the large string algebra of a connection from `K` to
`L` preserves the normalised trace, so it is injective.

## Main results

* `Published2.Paragroup.BiunitaryConnection.levelTrace_transport`
* `Published2.Paragroup.BiunitaryConnection.tr_embedding`
* `Published2.Paragroup.BiunitaryConnection.injective_embedding`
-/

open Matrix

namespace Published2.Paragroup.BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

theorem trace_transport {n : ℕ} (x : K.Level n) (d : W) :
    (α.transport n x d).trace = ∑ b, Fintype.card (α.Edge b d) * (x b).trace := by
  have h : α.transport n x d = α.amp n d * α.extend x d * (α.amp n d)ᴴ := rfl
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, (α.isRectUnitary_amp n d).conjTranspose_mul,
    Matrix.one_mul, trace_blockDiagonal']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [trace_kronecker, trace_one, mul_comm]

/-- The weights of the first vertices of the large strings add up to the eigenvalue of the vertical
edges times the sum for the strings in `K`. -/
theorem sum_start_large : ∑ᶠ s : Σ c, α.large.Start c, L.weight s.1 =
    α.dim * ∑ᶠ s : Σ a, K.Start a, K.weight s.1 := by
  have := K.finite_start
  have := Fintype.ofFinite (Σ a, K.Start a)
  let f : (Σ s : (Σ a, K.Start a), Σ c, α.Edge s.1 c) ≃ Σ c, α.large.Start c :=
    ⟨fun x => ⟨x.2.1, x.1.1, x.1.2, x.2.2⟩, fun y => ⟨⟨y.2.1, y.2.2.1⟩, y.1, y.2.2.2⟩, fun _ => rfl,
      fun _ => rfl⟩
  rw [← finsum_comp_equiv f, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← α.sum_lower, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  rfl

/-- The embedding preserves the trace of every level. -/
theorem levelTrace_transport {n : ℕ} (x : K.Level n) :
    α.large.levelTrace n (α.transport n x) = K.levelTrace n x := by
  have : Nonempty V := K.nonempty_start.map Sigma.fst
  have h {U : Type} [Fintype U] (Γ : StringGraph U) (y : Γ.Level n) :
      (∑ᶠ p : Σ v, Γ.Path n v, Γ.weight p.1 * y p.1 p.2 p.2 : ℂ) =
        ∑ v, Γ.weight v * (y v).trace := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    simp only [← Finset.mul_sum]
    rfl
  have h1 : ∑ d, (L.weight d * (α.transport n x d).trace : ℂ) =
      α.dim * ∑ b, K.weight b * (x b).trace := by
    simp only [trace_transport, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← α.sum_lower, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hd : (α.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 α.dim_pos.ne'
  simp only [StringGraph.levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h, h]
  change (∑ d, (L.weight d * (α.transport n x d).trace : ℂ)) /
    ((L.eigenvalue ^ n * ∑ᶠ s : Σ c, α.large.Start c, L.weight s.1 : ℝ) : ℂ) = _
  rw [h1, sum_start_large, α.eigenvalue_eq, mul_left_comm, Complex.ofReal_mul α.dim,
    mul_div_mul_left _ _ hd]

/-- The embedding of string algebras preserves the trace. -/
theorem tr_embedding (x : K.Alg) : α.large.tr (α.embedding x) = K.tr x := by
  induction x using DirectLimit.induction with | _ n x
  exact α.levelTrace_transport x

theorem injective_transport (n : ℕ) : Function.Injective (α.transport n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨r, hr, -, h⟩ := K.levelTrace_star_mul_self x
  refine h ?_
  rw [← Complex.ofReal_eq_zero, ← hr, ← α.levelTrace_transport, map_mul, hx, mul_zero, map_zero]

/-- The embedding of string algebras is injective. -/
theorem injective_embedding : Function.Injective α.embedding := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using DirectLimit.induction with | _ n x
  have h : α.large.ofLevel n (α.transport n x) = α.large.ofLevel n 0 := hx.trans (map_zero _).symm
  have h0 : x = 0 := α.injective_transport n
    ((α.large.injective_ofLevel n h).trans (map_zero (α.transport n)).symm)
  rw [h0]
  exact map_zero (K.ofLevel n)

end Published2.Paragroup.BiunitaryConnection

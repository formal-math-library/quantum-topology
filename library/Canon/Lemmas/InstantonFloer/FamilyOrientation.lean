/-
Signs of solutions over a family of cobordisms of links for orthogonal almost complex structures.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.CollarStructure
import Canon.Lemmas.InstantonFloer.StructureSigns

/-!
# Orthogonal structures over a family of cobordisms

The signs of solutions over a family of cobordisms of links are those of the orthogonal structure
that belongs to an almost complex structure and the metric.  If the almost complex structure is
orthogonal itself, these are its own signs.

## Main results

* `IsSingularCobordism.isometry_orthogonalStructure`: the orthogonal structure is an almost complex
  structure and an isometry.
* `IsSingularCobordism.orthogonalStructure_eq`: the orthogonal structure that belongs to an
  orthogonal one.
* `IsSingularCobordism.hasTransportSign_iff`: its signs.
* `TranslationFamily.complexOrientation_eq`: the orientation that it gives.
-/

open scoped Quaternion Matrix
open Metric (sphere)

noncomputable section

namespace SingularInstanton

/-- On a slice of an end the complement of the surface and the sheet is that of the link. -/
theorem IsEndSlice.sliceComplement_eq {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {f : Form → ℝ} {s t : ℝ} {S R : Set (ℝ × ℍ[ℝ])} {g : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
    {A : Pair} {Q : Form → Form}
    (h : IsEndSlice a f s (Prod.mk t ⁻¹' S) (Prod.mk t ⁻¹' R) g A Q) :
    sliceComplement S R t = Γ.complement := by
  ext x
  have h1 := Set.ext_iff.1 h.1 x
  have h2 := Set.ext_iff.1 h.2.1 x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1 h2
  simp only [sliceComplement, ArcLink.complement, ArcLink.singularSet, Set.mem_ofPred_eq, h1, h2,
    not_or]

namespace IsSingularCobordism

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {W : ℝ → Set ℍ[ℝ]} {G J : Gram4} {P P' : ℝ → Form → Form} {A₀ : PairPath} {S : Set (ℝ × ℍ[ℝ])}
  {s₁ s₀ : ℝ} (h : IsSingularCobordism W G P A₀ S s₁ s₀ a₁ a₀)
  (hJ : TranslationFamily.IsOrientation J S s₁ s₀ J₁ J₀)

section Point

variable {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t)
include h hx

/-- Off the surface the metric is positive definite. -/
private theorem posDef : s₁ < s₀ ∧ ‖x‖ = 1 ∧ (t, x) ∉ S ∧ (G t x).PosDef := by
  obtain ⟨R, f₁, f₀, ⟨hs, rfl⟩, ⟨-, -, -, hG⟩, -⟩ := h
  exact ⟨hs, hx.1, hx.2.1, hG.posDef hx.1 hx.2.1⟩

include hJ

/-- On the two ends the metric is that of a cylinder, and the structure that of a vector field. -/
private theorem ends : (t ≤ s₁ →
      (∃ g, G t x = productGram g) ∧ ∃ r > 0, ∀ k : Fin 3, J t x k.succ 0 = r * J₁.toFun k x) ∧
    (s₀ ≤ t →
      (∃ g, G t x = productGram g) ∧ ∃ r > 0, ∀ k : Fin 3, J t x k.succ 0 = r * J₀.toFun k x) := by
  obtain ⟨R, f₁, f₀, ⟨-, rfl⟩, -, -, he⟩ := h
  refine ⟨fun ht => ⟨⟨a₁.metric x, ?_⟩, ?_⟩, fun ht => ⟨⟨a₀.metric x, ?_⟩, ?_⟩⟩
  · have h1 := (he t).1 ht
    exact (h1.2.2 x (h1.sliceComplement_eq ▸ hx)).1.1
  · exact (hJ.2 x hx.1).1.imp fun r hr => ⟨hr.1, (hr.2 t ht).2⟩
  · have h1 := (he t).2.1 ht
    exact (h1.2.2 x (h1.sliceComplement_eq ▸ hx)).1.1
  · exact (hJ.2 x hx.1).2.imp fun r hr => ⟨hr.1, (hr.2 t ht).2⟩

/-- **The orthogonal structure** that belongs to an almost complex structure is an isometry and an
almost complex structure, and it induces the orientation. -/
theorem isometry_orthogonalStructure :
    let K := orthogonalStructure J G s₁ s₀ J₁.toFun J₀.toFun t x
    K * K = -1 ∧ IsPositive K ∧ Kᵀ * G t x * K = G t x := by
  obtain ⟨hs, hn, -, hG⟩ := h.posDef hx
  exact SingularInstanton.isometry_orthogonalStructure hs hG (hJ.1.mul_self t x hn)
    (hJ.1.isPositive t x hn) (h.ends hJ hx).1 (h.ends hJ hx).2

end Point

variable (ho : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J t x)ᵀ * G t x * J t x = G t x)
include h hJ ho

/-- **An orthogonal structure** is the orthogonal structure that belongs to it. -/
theorem orthogonalStructure_eq {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :
    orthogonalStructure J G s₁ s₀ J₁.toFun J₀.toFun t x = J t x := by
  obtain ⟨hs, hn, hS, hG⟩ := h.posDef hx
  exact SingularInstanton.orthogonalStructure_eq hs hG (hJ.1.mul_self t x hn)
    (hJ.1.isPositive t x hn) (ho t x hn hS) (h.ends hJ hx).1 (h.ends hJ hx).2

/-- **The signs of an orthogonal structure** are those of the structure that belongs to it. -/
theorem hasTransportSign_iff {b₁ : ℝ → Border PairPath PairPath} {b₀ : Border PairPath PairPath}
    {A : PairPath} {σ : ℤ} :
    HasTransportSign W G P' (orthogonalStructure J G s₁ s₀ J₁.toFun J₀.toFun) b₁ b₀ A σ ↔
      HasTransportSign W G P' J b₁ b₀ A σ := by
  have h1 (t : ℝ) (x : ℍ[ℝ]) (hx : x ∈ W t) := h.orthogonalStructure_eq hJ ho hx
  exact ⟨fun h2 => h2.congr h1, fun h2 => h2.congr fun t x hx => (h1 t x hx).symm⟩

/-- **Products of signs for an orthogonal structure** are those of the structure that belongs to
it. -/
theorem hasProductSign_iff {A : PairPath} {o o₁ o₀ : Set (Border PairPath PairPath)} {σ : ℤ} :
    HasProductSign W G P' (orthogonalStructure J G s₁ s₀ J₁.toFun J₀.toFun) A o o₁ o₀ σ ↔
      HasProductSign W G P' J A o o₁ o₀ σ :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => forall₂_congr fun _ _ =>
    h.hasTransportSign_iff hJ ho

end IsSingularCobordism

/-- **The orientation that an orthogonal almost complex structure gives** at a parameter of a family
of cobordisms. -/
theorem TranslationFamily.complexOrientation_eq {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {N : ℕ}
    {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
    {G J : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {P' : ℝ → Form → Form}
    {A₀ : (Fin N → ℝ) → PairPath} {τ : Fin N → ℝ} {S : Set (ℝ × ℍ[ℝ])}
    (h : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (lower I hI τ) (upper I hI τ) a₁ a₀)
    (hJ : IsOrientation (J τ) S (lower I hI τ) (upper I hI τ) J₁ J₀)
    (ho : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J τ t x)ᵀ * G τ t x * J τ t x = G τ t x)
    {b₁ b₀ : Border PairPath PairPath} :
    complexOrientation I hI W G P A₀ J a₁ J₁ a₀ J₀ b₁ b₀ τ =
      {b | (cobordismSpaces (W τ) (G τ)).IsFraming
          (cobordismOperator (W τ) (G τ) (P τ) (baseConnection I hI A₀ a₁ a₀ τ)) b ∧
        HasProductSign (W τ) (G τ) (P τ) (J τ) (baseConnection I hI A₀ a₁ a₀ τ) {b} {b₁} {b₀} 1} :=
  Set.ext fun _ => (and_iff_right ⟨S, P', h, hJ⟩).trans
    (and_congr_right fun _ => h.hasProductSign_iff hJ ho)

end SingularInstanton

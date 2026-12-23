/-
Continuity of the frames of triangles and of the limit values of new flags at the corners.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FlagLimit
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TurnLimit

/-!
# Frames of triangles near given coordinates

The change between the frames of two sides of a generic triple and the crossing of a side are
continuous in the coordinates.  So if the new flag at each corner tends, in the frame of the side
after it, to the flag of the next corner, then in the frame of one side the new flags of a
triangle tend to those of the rotated triangle, and those of a quadrilateral to the rotated ones.
Their duals then have the vertex and edge functions of the limit.

## Main statements

* `GarsideBaxter.DonaldsonThomas.tendstoRep_projFrame_rotate`: the change of the side.
* `GarsideBaxter.DonaldsonThomas.tendsto_vertexCoordinate_cornerImage`: the limit in a triangle.
* `GarsideBaxter.DonaldsonThomas.tendsto_edgeCoordinate_cornerImage`: in a quadrilateral.
-/

open Matrix Filter Topology FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {α : Type*} {m : ℕ} {l : Filter α}

/-- The forms of a table are continuous in its factors. -/
theorem tendsto_tableRow {ρ : α → ℕ → ℕ → ℝ} {ρ₀ : ℕ → ℕ → ℝ}
    (h : ∀ a c, a + c + 1 < m → Tendsto (fun t => ρ t a c) l (𝓝 (ρ₀ a c))) :
    ∀ {c a : ℕ}, a + c < m →
      Tendsto (fun t => (tableRow (ρ t) c a : Fin m → ℝ)) l (𝓝 (tableRow ρ₀ c a)) := by
  intro c
  induction c with
  | zero => intro a _; exact tendsto_const_nhds
  | succ c ih =>
    intro a hac
    simp only [tableRow]
    exact (h a c (by omega)).smul ((ih (by omega)).add (ih (by omega)))

variable {S : α → Fin 3 → Flag ℝ m} {S₀ : Fin 3 → Flag ℝ m}

/-- The vertex functions of rotated triples converge with those of the triples. -/
theorem tendsto_vertexCoordinate_rotate
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1)))
    (k : Fin 3) (w : TripleIndex m) :
    Tendsto (fun a => vertexCoordinate (fun i => S a (k + i)) w.1) l
      (𝓝 (vertexCoordinate (fun i => S₀ (k + i)) w.1)) := by
  obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 w.2
  rw [Finset.Nat.mem_antidiagonalTuple] at hs
  have hs3 : w.1 0 + w.1 1 + w.1 2 = m := by rwa [← Fin.sum_univ_three]
  simp only [fun G : Fin 3 → Flag ℝ m => vertexCoordinate_rotate G k hs3 hpos]
  exact hv ⟨fun i => w.1 (i - k), Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2
    ((Fintype.sum_equiv (Equiv.subRight k) _ _ fun i => rfl).trans hs), fun i => hpos _⟩⟩

/-- **The change to the frame of the next side is continuous** in the vertex functions. -/
theorem tendstoRep_projFrame_rotate_one (hm : 0 < m) (hS : ∀ᶠ a in l, IsGenericTriple (S a))
    (hS₀ : IsGenericTriple S₀)
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1))) :
    TendstoRep ProjGenLinGroup.mk l
      (fun a => projFrame (fun i => S a (1 + i)) * (projFrame (S a))⁻¹)
      (projFrame (fun i => S₀ (1 + i)) * (projFrame S₀)⁻¹) := by
  rw [projFrame_rotate hS₀ hm]
  refine tendstoRep_of_tendsto (M := fun a => turnMatrix (tripleTable (S a))) _ ?_
    (hS.mono fun a ha g hg => ?_)
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine tendsto_const_nhds.mul (tendsto_pi_nhds.1
      (tendsto_tableRow (fun b c hbc => ?_) (show 0 + (i.rev : ℕ) < m by omega)) j)
    refine Tendsto.inv₀ (tendsto_finsetProd _ fun k _ => ?_) (Finset.prod_ne_zero_iff.2 fun k _ =>
      extendTriples_ne_zero (vertexCoordinate_ne_zero hS₀) _ _ _)
    exact tendsto_extendTriples hv _ _ _
  · rw [projFrame_rotate ha hm]
    exact congrArg _ (Units.ext hg)

/-- **The changes between the frames of the sides are continuous** in the vertex functions. -/
theorem tendstoRep_projFrame_rotate (hm : 0 < m) (hS : ∀ᶠ a in l, IsGenericTriple (S a))
    (hS₀ : IsGenericTriple S₀)
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1)))
    (k : Fin 3) :
    TendstoRep ProjGenLinGroup.mk l
      (fun a => projFrame (fun i => S a (k + i)) * (projFrame (S a))⁻¹)
      (projFrame (fun i => S₀ (k + i)) * (projFrame S₀)⁻¹) := by
  fin_cases k
  · simpa using tendstoRep_const (l := l) (π := ProjGenLinGroup.mk) (1 : GL (Fin m) ℝ)
  · exact tendstoRep_projFrame_rotate_one hm hS hS₀ hv
  · have h1 := tendstoRep_projFrame_rotate_one hm hS hS₀ hv
    have h2 := tendstoRep_projFrame_rotate_one hm (hS.mono fun a ha => ha.rotate 1)
      (hS₀.rotate 1) (tendsto_vertexCoordinate_rotate hv 1)
    have e : ∀ i : Fin 3, (1 : Fin 3) + (1 + i) = 2 + i := fun i => (add_assoc 1 1 i).symm
    simpa [e, mul_assoc] using h2.mul h1

/-- What tends in the frame of a side to a flag does so in the frame of the first side. -/
theorem tendstoRep_projFrame_smul (hm : 0 < m) (hS : ∀ᶠ a in l, IsGenericTriple (S a))
    (hS₀ : IsGenericTriple S₀)
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1)))
    (k : Fin 3) {Φ : α → Flag ℝ m} {Φ₀ : Flag ℝ m}
    (hΦ : TendstoRep QuotientGroup.mk l (fun a => projFrame (fun i => S a (k + i)) • Φ a)
      (projFrame (fun i => S₀ (k + i)) • Φ₀)) :
    TendstoRep QuotientGroup.mk l (fun a => projFrame (S a) • Φ a) (projFrame S₀ • Φ₀) := by
  have h := (tendstoRep_projFrame_rotate hm hS hS₀ hv k).inv.smul hΦ
  simpa [mul_smul] using h

/-- A flag that tends in the frame of the side after a corner to the next one tends to it in the
frame of the first side. -/
theorem tendstoRep_cornerImage_projFrame (hm : 0 < m) (hS : ∀ᶠ a in l, IsGenericTriple (S a))
    (hS₀ : IsGenericTriple S₀)
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1)))
    (k : Fin 3) {Φ : α → Flag ℝ m}
    (hΦ : TendstoRep QuotientGroup.mk l (fun a => projFrame (fun i => S a (k + i)) • Φ a)
      ((revFrame : GL (Fin m) ℝ) : Flag ℝ m)) :
    TendstoRep QuotientGroup.mk l (fun a => projFrame (S a) • Φ a)
      (projFrame S₀ • S₀ (k + 1)) :=
  tendstoRep_projFrame_smul hm hS hS₀ hv k
    ((projFrame_smul_first (hS₀.rotate k) hm).2.symm ▸ hΦ)

/-- The crossing is continuous in the edge functions. -/
theorem tendstoRep_crossClass {ξ : α → ℕ → ℝ} {ξ₀ : ℕ → ℝ}
    (hξ : ∀ n, 0 < n → n < m → Tendsto (fun a => ξ a n) l (𝓝 (ξ₀ n)))
    (hξ₀ : ∀ n, 0 < n → n < m → ξ₀ n ≠ 0) :
    TendstoRep ProjGenLinGroup.mk l (fun a => (crossClass (ξ a) : PGL(m, ℝ)))
      (crossClass ξ₀) := by
  have hne : ∀ᶠ a in l, ∀ n ∈ Finset.range m, 0 < n → ξ a n ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun n hn => by
      by_cases h0 : 0 < n
      · exact ((hξ n h0 (Finset.mem_range.1 hn)).eventually_ne
          (hξ₀ n h0 (Finset.mem_range.1 hn))).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h h0
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hξ₀)]
  refine tendstoRep_of_tendsto (M := fun a => crossMatrix (ξ a)) _ ?_
    (hne.mono fun a ha g hg => ?_)
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [crossMatrix, Matrix.of_apply, GeneralLinearGroup.val_mkOfDetNeZero]
    split_ifs
    · exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun k hk => hξ _ k.succ_pos
        (by have := Finset.mem_range.1 hk; omega))
    · exact tendsto_const_nhds
  · rw [crossClass, dif_pos (det_crossMatrix_ne_zero fun n h0 hn =>
      ha n (Finset.mem_range.2 hn) h0)]
    exact congrArg _ (Units.ext hg)

/-- **The limit in a triangle**: if the new flag at each corner tends in the frame of the side
after it to the flag of the next corner, the vertex functions of the duals tend to those of the
dual of the rotated limit triangle. -/
theorem tendsto_vertexCoordinate_cornerImage (hm : 0 < m)
    (hS : ∀ᶠ a in l, IsGenericTriple (S a)) (hS₀ : IsGenericTriple S₀)
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1)))
    {Φ Ψ : α → Fin 3 → Flag ℝ m}
    (hΦ : ∀ k, TendstoRep QuotientGroup.mk l
      (fun a => projFrame (fun i => S a (k + i)) • Φ a k) ((revFrame : GL (Fin m) ℝ) : Flag ℝ m))
    (hΨ : ∀ᶠ a in l, ∀ k, IsDualFlag (Φ a k) (Ψ a k)) {Ψ₀ : Fin 3 → Flag ℝ m}
    (hΨ₀ : ∀ k, IsDualFlag (S₀ (k + 1)) (Ψ₀ k)) {w : Fin 3 → ℕ}
    (h0 : vertexCoordinate Ψ₀ w ≠ 0) :
    Tendsto (fun a => vertexCoordinate (Ψ a) w) l (𝓝 (vertexCoordinate Ψ₀ w)) := by
  have h := tendsto_vertexCoordinate (l := l)
    (Φ := fun a k => contragredient (projFrame (S a)) • Ψ a k)
    (Φ₀ := fun k => contragredient (projFrame S₀) • Ψ₀ k) (fun k =>
      (tendstoRep_cornerImage_projFrame hm hS hS₀ hv k (hΦ k)).dual
        (hΨ.mono fun a ha => (ha k).smul _) ((hΨ₀ k).smul _)) (w := w)
    (by rwa [vertexCoordinate_smul])
  simpa only [vertexCoordinate_smul] using h

variable {S' : α → Fin 3 → Flag ℝ m} {S₀' : Fin 3 → Flag ℝ m}

/-- **The limit in a quadrilateral**: two triangles glued along their first sides by the edge
functions `ξ`; the edge functions of the duals of the new flags tend to those of the dual of the
rotated limit quadrilateral. -/
theorem tendsto_edgeCoordinate_cornerImage (hm : 0 < m)
    (hS : ∀ᶠ a in l, IsGenericTriple (S a)) (hS₀ : IsGenericTriple S₀)
    (hv : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S a) w.1) l (𝓝 (vertexCoordinate S₀ w.1)))
    (hS' : ∀ᶠ a in l, IsGenericTriple (S' a)) (hS₀' : IsGenericTriple S₀')
    (hv' : ∀ w : TripleIndex m,
      Tendsto (fun a => vertexCoordinate (S' a) w.1) l (𝓝 (vertexCoordinate S₀' w.1)))
    {ξ : α → ℕ → ℝ} {ξ₀ : ℕ → ℝ}
    (hξ : ∀ n, 0 < n → n < m → Tendsto (fun a => ξ a n) l (𝓝 (ξ₀ n)))
    (hξ₀ : ∀ n, 0 < n → n < m → ξ₀ n ≠ 0)
    {Φ Φ' : α → Fin 3 → Flag ℝ m} {Ψ : α → Fin 4 → Flag ℝ m}
    (hglue : ∀ᶠ a in l, crossingElement (S a) (S' a) (ξ a) • Φ a 0 = Φ' a 1)
    (hΦ : ∀ k, k ≠ 0 → TendstoRep QuotientGroup.mk l
      (fun a => projFrame (fun i => S a (k + i)) • Φ a k) ((revFrame : GL (Fin m) ℝ) : Flag ℝ m))
    (hΦ' : ∀ k, k ≠ 0 → TendstoRep QuotientGroup.mk l
      (fun a => projFrame (fun i => S' a (k + i)) • Φ' a k) ((revFrame : GL (Fin m) ℝ) : Flag ℝ m))
    (hΨ : ∀ᶠ a in l, ∀ k, IsDualFlag
      (![Φ a 0, (crossingElement (S a) (S' a) (ξ a))⁻¹ • Φ' a 2, Φ a 1, Φ a 2] k) (Ψ a k))
    {Ψ₀ : Fin 4 → Flag ℝ m}
    (hΨ₀ : ∀ k, IsDualFlag
      (![S₀ 0, (crossingElement S₀ S₀' ξ₀)⁻¹ • S₀' 2, S₀ 1, S₀ 2] (k + 1)) (Ψ₀ k))
    {n : ℕ} (h0 : edgeCoordinate Ψ₀ n ≠ 0) :
    Tendsto (fun a => edgeCoordinate (Ψ a) n) l (𝓝 (edgeCoordinate Ψ₀ n)) := by
  have hcross : ∀ (T T' : Fin 3 → Flag ℝ m) (x : ℕ → ℝ) (F : Flag ℝ m),
      projFrame T • (crossingElement T T' x)⁻¹ • F =
        (crossClass x : PGL(m, ℝ))⁻¹ • projFrame T' • F := fun T T' x F => by
    simp [crossingElement, mul_smul]
  have hξ' := (tendstoRep_crossClass hξ hξ₀).inv
  have hin : ∀ k, k ≠ 0 →
      TendstoRep QuotientGroup.mk l (fun a => projFrame (S a) • Φ a k)
        (projFrame S₀ • S₀ (k + 1)) :=
    fun k hk => tendstoRep_cornerImage_projFrame hm hS hS₀ hv k (hΦ k hk)
  have hout : ∀ k, k ≠ 0 →
      TendstoRep QuotientGroup.mk l
        (fun a => projFrame (S a) • (crossingElement (S a) (S' a) (ξ a))⁻¹ • Φ' a k)
        (projFrame S₀ • (crossingElement S₀ S₀' ξ₀)⁻¹ • S₀' (k + 1)) := fun k hk => by
    simp only [hcross]
    exact hξ'.smul (tendstoRep_cornerImage_projFrame hm hS' hS₀' hv' k (hΦ' k hk))
  have hC : (crossingElement S₀ S₀' ξ₀)⁻¹ • S₀' 0 = S₀ 1 := by
    rw [← (crossingElement_spec hS₀ hS₀' hm hξ₀).2.1, inv_smul_smul]
  have h := tendsto_edgeCoordinate (l := l)
    (Φ := fun a k => contragredient (projFrame (S a)) • Ψ a k)
    (Φ₀ := fun k => contragredient (projFrame S₀) • Ψ₀ k) (fun k => ?_) (n := n)
    (by rwa [edgeCoordinate_smul])
  · simpa only [edgeCoordinate_smul] using h
  refine TendstoRep.dual (Φ := fun a => projFrame (S a) •
      ![Φ a 0, (crossingElement (S a) (S' a) (ξ a))⁻¹ • Φ' a 2, Φ a 1, Φ a 2] k) ?_
    (hΨ.mono fun a ha => (ha k).smul _) ((hΨ₀ k).smul _)
  fin_cases k
  · refine (hout 1 (by decide)).congr (hglue.mono fun a ha => ?_)
    show _ = projFrame (S a) • Φ a 0
    rw [← ha, inv_smul_smul]
  · exact hC ▸ hout 2 (by decide)
  · exact hin 1 (by decide)
  · exact hin 2 (by decide)

end GarsideBaxter.DonaldsonThomas

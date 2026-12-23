/-
The shear-bend parameter of a pleated surface along an edge does not depend on the lifted faces
nor on the direction of the edge.
-/
import Canon.Lemmas.Hyperbolic.ShearBend

/-!
# The cross-ratio along an edge of a pleated surface is well defined

Two pairs of lifted faces along lifts of one interior edge differ by a covering transformation,
through which the developing map of a pleated surface changes by an isometry of hyperbolic space
(`exists_smul_eq_of_lifts`).  The ideal vertices of two developed faces that meet along a lifted
edge agree at the two ends of that edge (`HasIdealVertex.eq_of_adjacent`).  Hence the cross-ratio
of the four ideal vertices around an edge is the same for every pair of adjacent lifted faces,
read from either side of the edge (`exists_crossRatio_eq_of_pair`): it is enough to find the
vertices of one pair.
-/

open Topology Filter Matrix

open scoped OnePoint

namespace Hyperbolic

open Surface Teichmuller UpperHalfSpace Pleated

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- In the homotopy classes of paths, following a path `q` after `α` and returning along `q`
before `β` backwards is the same as following `α` and returning along `β`. -/
theorem mk_trans_trans_symm_cancel {s v w : S} (α β : Path s v) (q : Path v w) :
    Path.Homotopic.Quotient.mk ((α.trans q).trans (β.trans q).symm) =
      Path.Homotopic.Quotient.mk (α.trans β.symm) := by
  rw [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q),
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- The class of `Hyperbolic.deckClass` is unchanged when the two paths are prolonged by two
paths with the same image in the base. -/
theorem deckClass_trans_of_map_eq (p : C(X, S)) {x₀' x x' y y' : X} {x₀ : S} (h₀ : p x₀' = x₀)
    (a : Path x₀' x) (b : Path x₀' y) (qa : Path x x') (qb : Path y y') (hxy : p x = p y)
    (hq : ∀ t, p (qa t) = p (qb t)) (hxy' : p x' = p y') :
    deckClass p h₀ (a.trans qa) (b.trans qb) hxy' = deckClass p h₀ a b hxy := by
  subst h₀
  unfold deckClass
  congr 1
  have eL : (((a.trans qa).map p.continuous).cast rfl rfl).trans
      (((b.trans qb).map p.continuous).symm.cast hxy' rfl) =
      ((a.map p.continuous).trans (qa.map p.continuous)).trans
        ((((b.map p.continuous).cast rfl hxy).trans (qa.map p.continuous)).symm) := by
    refine Path.ext (funext fun t => ?_)
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply,
      Function.comp_apply]
    split_ifs <;> first | rfl | exact (hq _).symm
  have eR : ((a.map p.continuous).cast rfl rfl).trans
      ((b.map p.continuous).symm.cast hxy rfl) =
      (a.map p.continuous).trans (((b.map p.continuous).cast rfl hxy).symm) := by
    refine Path.ext (funext fun t => ?_)
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply,
      Function.comp_apply]
  rw [eL, eR]
  exact mk_trans_trans_symm_cancel _ _ _

/-- The class of `Hyperbolic.deckClass` does not change when the end points of the two paths are
renamed. -/
theorem deckClass_cast (p : C(X, S)) {x₀' x x₁ y y₁ : X} {x₀ : S} (h₀ : p x₀' = x₀)
    (a : Path x₀' x) (b : Path x₀' y) (ex : x₁ = x) (ey : y₁ = y) (h : p x = p y)
    (h₁ : p x₁ = p y₁) :
    deckClass p h₀ (a.cast rfl ex) (b.cast rfl ey) h₁ = deckClass p h₀ a b h := by
  subst ex ey
  rfl

/-- **Two lifts of a pair of maps differ by one isometry.**  Let `(f, ρ)` be a pleated surface
on the universal cover `p : X → S`.  Let `J`, `K` be two maps of the ideal triangle to `X` with
the same projection to `S`, and `J'`, `K'` two others, such that `J` and `J'` take the same
value at some points `y₀`, `y₀'`, and `K` and `K'` as well.  Then one matrix `g` moves `f ∘ J`
to `f ∘ K` and `f ∘ J'` to `f ∘ K'`: the covering transformation that carries `J y₀` to `K y₀`
carries all of `J` to `K` and all of `J'` to `K'`. -/
theorem exists_smul_eq_of_lifts {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X} {x₀ : S}
    {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ} {f : X → UpperHalfSpace}
    (h : IsPleatedSurface T p x₀' ρ f) {J K J' K' : idealTriangle → X} (hJ : Continuous J)
    (hK : Continuous K) (hJ' : Continuous J') (hK' : Continuous K')
    (hJK : ∀ y, p (J y) = p (K y)) (hJK' : ∀ y, p (J' y) = p (K' y)) {y₀ y₀' : idealTriangle}
    (e : J y₀ = J' y₀') (e' : K y₀ = K' y₀') :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (∀ y, f (K y) = g • f (J y)) ∧ ∀ y, f (K' y) = g • f (J' y) := by
  obtain ⟨-, -, hsc, -, -, h₀, heq⟩ := h
  have := simplyConnectedSpace_idealTriangle
  let a₀ : Path x₀' (J y₀) := PathConnectedSpace.somePath _ _
  let b₀ : Path x₀' (K y₀) := PathConnectedSpace.somePath _ _
  refine ⟨ρ (deckClass p h₀ a₀ b₀ (hJK y₀)), fun y => ?_, fun y => ?_⟩
  · let c : Path y₀ y := PathConnectedSpace.somePath _ _
    have h1 := heq (J y) (K y) (a₀.trans (c.map hJ)) (b₀.trans (c.map hK)) (hJK y)
    rw [deckClass_trans_of_map_eq p h₀ a₀ b₀ (c.map hJ) (c.map hK) (hJK y₀)
      (fun t => hJK (c t)) (hJK y)] at h1
    exact h1
  · let c : Path y₀' y := PathConnectedSpace.somePath _ _
    have h1 := heq (J' y) (K' y) ((a₀.cast rfl e.symm).trans (c.map hJ'))
      ((b₀.cast rfl e'.symm).trans (c.map hK')) (hJK' y)
    rw [deckClass_trans_of_map_eq p h₀ (a₀.cast rfl e.symm) (b₀.cast rfl e'.symm) (c.map hJ')
      (c.map hK') (hJK' y₀') (fun t => hJK' (c t)) (hJK' y),
      deckClass_cast p h₀ a₀ b₀ e.symm e'.symm (hJK y₀) (hJK' y₀')] at h1
    exact h1

/-- The point of the side `k` of the ideal triangle at the parameter `1` is the vertex
`k + 1`. -/
private theorem sideAt_one (k : Fin 3) : sideAt k 1 = Pi.single (k + 1) 1 := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [sideAt]

/-- The point of the side `k` of the ideal triangle at the parameter `0` is the vertex `k`. -/
private theorem sideAt_zero (k : Fin 3) : sideAt k 0 = Pi.single k 1 := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [sideAt]

/-- The point of a side of the ideal triangle depends continuously on the parameter. -/
private theorem continuous_sideAt (k : Fin 3) : Continuous (sideAt k) := by
  refine continuous_pi fun i => ?_
  unfold sideAt
  split_ifs <;> fun_prop

omit [TopologicalSpace X] in
/-- **The ideal vertices of two developed faces agree at the ends of a common side.**  Let two
lifted faces `J`, `J'` agree at the glued points of the side `k` of the first and the side `k'`
of the second.  If `f ∘ J` has an ideal vertex at its corner `k + 1` and `f ∘ J'` one at its
corner `k'`, the two are equal: both are the limit of `f` along the common lifted edge, towards
its forward end. -/
theorem HasIdealVertex.eq_of_adjacent {T : IdealTriangulation S F E}
    {f : X → UpperHalfSpace} {φ φ' : F} {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k'))
    (hs : T.side φ k = T.side φ' k') {J J' : idealTriangle → X}
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {w w' : OnePoint ℂ} (hw : HasIdealVertex (fun y => f (J y)) (k + 1) w)
    (hw' : HasIdealVertex (fun y => f (J' y)) k' w') : w = w' := by
  have hne1 : (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)).NeBot := by
    rw [← mem_closure_iff_comap_neBot, closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hval : Tendsto (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)
      (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) (𝓝 1) := tendsto_comap
  have h1 : Tendsto (fun s : Set.Ioo (0 : ℝ) 1 => sidePoint k s)
      (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 1) 1))) := by
    rw [tendsto_comap_iff, ← sideAt_one]
    exact ((continuous_sideAt k).tendsto 1).comp hval
  have h2 : Tendsto (fun s : Set.Ioo (0 : ℝ) 1 => sidePoint k' (flipParam s))
      (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k' 1))) := by
    rw [tendsto_comap_iff, ← sideAt_zero]
    have hc : Continuous fun t : ℝ => sideAt k' (1 - t) :=
      (continuous_sideAt k').comp (continuous_const.sub continuous_id)
    have h3 := (hc.tendsto 1).comp hval
    rw [sub_self] at h3
    exact h3
  have e : (fun s : Set.Ioo (0 : ℝ) 1 => f (J' (sidePoint k' (flipParam s)))) =
      fun s => f (J (sidePoint k s)) := funext fun s => by
    rw [hadj (sidePoint k s) (sidePoint k' (flipParam s)) (sidePoint_add_two k s)
      (sidePoint_add_two k' _) (faceMap_sidePoint_eq T hne hs s)]
  have t1 : Tendsto (fun s : Set.Ioo (0 : ℝ) 1 => f (J (sidePoint k s)))
      (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) (idealNhds w) := hw.comp h1
  have t2 : Tendsto (fun s : Set.Ioo (0 : ℝ) 1 => f (J' (sidePoint k' (flipParam s))))
      (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) (idealNhds w') := hw'.comp h2
  rw [e] at t2
  exact eq_of_tendsto_idealNhds t1 t2

/-- **The cross-ratio along an edge does not depend on the lifted faces nor on the direction of
the edge.**  Let `(f, ρ)` be a pleated surface, and let `J`, `J'` be two lifted faces that meet
along a lift of an edge, the side `k` of the first and the side `k'` of the second, whose
developed faces have the ideal vertices `v` and `v'` at their three corners, the vertices
`v (k + 2)` and `v' (k' + 2)` off the edge being different from its end points `v k` and
`v (k + 1)`.  Then any two lifted faces `K`, `K'` that meet along a lift of the same edge, in
either order, have ideal vertices with the same cross-ratio: the covering transformation that
carries the first pair to the second acts on hyperbolic space by an isometry, which carries
ideal vertices to ideal vertices and keeps the cross-ratio; and reading the edge from its other
side exchanges the two end points and the two other vertices. -/
theorem exists_crossRatio_eq_of_pair {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} (h : IsPleatedSurface T p x₀' ρ f) {e : E} {φ φ' : F}
    {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hk : T.side φ k = e) (hk' : T.side φ' k' = e)
    {J J' : idealTriangle → X} (hJ : IsFaceLift T p φ J) (hJ' : IsFaceLift T p φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {v v' : Fin 3 → OnePoint ℂ} (hv : ∀ i, HasIdealVertex (fun y => f (J y)) i (v i))
    (hv' : ∀ i, HasIdealVertex (fun y => f (J' y)) i (v' i))
    (h1 : v (k + 2) ≠ v (k + 1)) (h2 : v (k + 2) ≠ v k) (h3 : v' (k' + 2) ≠ v (k + 1))
    (h4 : v' (k' + 2) ≠ v k)
    {ψ ψ' : F} {m m' : Fin 3} (hne' : (ψ, m) ≠ (ψ', m')) (hm : T.side ψ m = e)
    (hm' : T.side ψ' m' = e) {K K' : idealTriangle → X} (hK : IsFaceLift T p ψ K)
    (hK' : IsFaceLift T p ψ' K')
    (hadj' : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (m + 2) = 0 →
      (y' : Fin 3 → ℝ) (m' + 2) = 0 → T.faceMap ψ y = T.faceMap ψ' y' → K y = K' y') :
    ∃ zm zp zl zr : OnePoint ℂ,
      HasIdealVertex (fun y => f (K y)) m zm ∧ HasIdealVertex (fun y => f (K y)) (m + 1) zp ∧
      HasIdealVertex (fun y => f (K y)) (m + 2) zl ∧
      HasIdealVertex (fun y => f (K' y)) (m' + 2) zr ∧
      zl ≠ zp ∧ zl ≠ zm ∧ zr ≠ zp ∧ zr ≠ zm ∧
      -(idealBracket (v (k + 2)) (v (k + 1)) * idealBracket (v' (k' + 2)) (v k)) /
          (idealBracket (v (k + 2)) (v k) * idealBracket (v' (k' + 2)) (v (k + 1))) =
        -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp) := by
  have hs : T.side φ k = T.side φ' k' := hk.trans hk'.symm
  have hadjs : ∀ y' y : idealTriangle, (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      (y : Fin 3 → ℝ) (k + 2) = 0 → T.faceMap φ' y' = T.faceMap φ y → J' y' = J y :=
    fun y' y hy' hy hyy => (hadj y y' hy hy' hyy.symm).symm
  -- the end points of the common edge, read on the second face
  have ep : v' k' = v (k + 1) := ((hv (k + 1)).eq_of_adjacent hne hs hadj (hv' k')).symm
  have em : v' (k' + 1) = v k := (hv' (k' + 1)).eq_of_adjacent hne.symm hs.symm hadjs (hv k)
  obtain ⟨y₀, y₀', hy₀, hy₀', hyy⟩ := exists_glued_points T hne hs
  -- the two sides of the edge
  have hp1 : (ψ, m) = (φ, k) ∨ (ψ, m) = (φ', k') := by
    rcases T.side_le_two (φ, k) (φ', k') (ψ, m) hs (hk'.trans hm.symm) with h | h | h
    · exact absurd h hne
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have hp2 : (ψ', m') = (φ, k) ∨ (ψ', m') = (φ', k') := by
    rcases T.side_le_two (φ, k) (φ', k') (ψ', m') hs (hk'.trans hm'.symm) with h | h | h
    · exact absurd h hne
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have hcases : (ψ, m) = (φ, k) ∧ (ψ', m') = (φ', k') ∨ (ψ, m) = (φ', k') ∧ (ψ', m') = (φ, k) := by
    rcases hp1 with a | a <;> rcases hp2 with b | b
    · exact absurd (a.trans b.symm) hne'
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
    · exact absurd (a.trans b.symm) hne'
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
    obtain ⟨g, hg, hg'⟩ := exists_smul_eq_of_lifts h hJ.1 hK.1 hJ'.1 hK'.1
      (fun y => (hJ.2 y).trans (hK.2 y).symm) (fun y => (hJ'.2 y).trans (hK'.2 y).symm)
      (hadj y₀ y₀' hy₀ hy₀' hyy) (hadj' y₀ y₀' hy₀ hy₀' hyy)
    have hinj := MulAction.injective (SpecialLinearGroup.toGL g) (β := OnePoint ℂ)
    exact ⟨_, _, _, _, ((hv m).smul g).congr hg, ((hv (m + 1)).smul g).congr hg,
      ((hv (m + 2)).smul g).congr hg, ((hv' (m' + 2)).smul g).congr hg', hinj.ne h1, hinj.ne h2,
      hinj.ne h3, hinj.ne h4, (crossRatio_smul g (v m) (v (m + 1)) (v (m + 2)) (v' (m' + 2))).symm⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
    obtain ⟨g, hg, hg'⟩ := exists_smul_eq_of_lifts h hJ.1 hK'.1 hJ'.1 hK.1
      (fun y => (hJ.2 y).trans (hK'.2 y).symm) (fun y => (hJ'.2 y).trans (hK.2 y).symm)
      (hadj y₀ y₀' hy₀ hy₀' hyy) (hadj' y₀' y₀ hy₀' hy₀ hyy.symm).symm
    have hinj := MulAction.injective (SpecialLinearGroup.toGL g) (β := OnePoint ℂ)
    refine ⟨_, _, _, _, ((hv' m).smul g).congr hg', ((hv' (m + 1)).smul g).congr hg',
      ((hv' (m + 2)).smul g).congr hg', ((hv (m' + 2)).smul g).congr hg, ?_, ?_, ?_, ?_, ?_⟩
    · rw [em]
      exact hinj.ne h4
    · rw [ep]
      exact hinj.ne h3
    · rw [em]
      exact hinj.ne h2
    · rw [ep]
      exact hinj.ne h1
    · rw [em, ep, crossRatio_smul g (v (m' + 1)) (v m') (v' (m + 2)) (v (m' + 2))]
      exact (crossRatio_swap (v m') (v (m' + 1)) (v (m' + 2)) (v' (m + 2))).symm

end Hyperbolic

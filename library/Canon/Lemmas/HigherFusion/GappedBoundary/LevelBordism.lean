import Canon.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# Bordisms cut out by several equations

A smooth map `G` on `ℝ^r × ℝ^d` with `c` components cuts a bordism of dimension `n = r + d - c`
out of a box when its zero set there is bounded, its derivative is onto along it and the zero set
is cut transversally.  The tangent spaces are then the kernels of the derivative.

## Main definitions and results

* `HigherFusion.LevelBordism.IsCut I G`: the conditions.
* `HigherFusion.LevelBordism.simplex`: the bordism.
* `HigherFusion.LevelBordism.mem_verticalSpace`: its tangent spaces.
-/

open scoped ContDiff

namespace HigherFusion.LevelBordism

open HigherBord

variable {r n d c : ℕ} {k : Fin d → ℕ} {I : ∀ i : Fin d, IntSimplex (k i) 0}
  {G : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ}

/-- The zero set of `G` over the box of the intervals `I`. -/
def carrier (I : ∀ i : Fin d, IntSimplex (k i) 0) (G : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ) :
    Set (Total r d 0) :=
  {x | G (x.1, x.2.1) = 0 ∧ x.2 ∈ boxFamily I}

/-- The zero set is bounded, regular and transversal to the cuts. -/
structure IsCut (I : ∀ i : Fin d, IntSimplex (k i) 0)
    (G : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  bounded : Bornology.IsBounded (Prod.fst '' carrier I G)
  regular : ∀ x ∈ carrier I G, Function.Surjective (fderiv ℝ G (x.1, x.2.1))
  cut : ∀ i j, ∀ x ∈ carrier I G, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
    ∀ w : Fin d → ℝ, ∃ u : (Fin r → ℝ) × (Fin d → ℝ),
      fderiv ℝ G (x.1, x.2.1) u = 0 ∧ ∀ m, i ≤ m → u.2 m = w m

/-- The equations in the ambient space: those of `G` and that of the extended simplex. -/
def equation (G : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ) (e : Ambient r d 0) :
    Fin (c + 1) → ℝ :=
  Fin.snoc (G (e.1, e.2.1)) (e.2.2 0 - 1)

/-- The equations are smooth. -/
theorem contDiff_equation (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (equation G) := by
  rw [contDiff_pi]
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [equation, Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [equation, Fin.snoc_castSucc]
    exact (contDiff_pi.1 hG i).comp (contDiff_fst.prodMk contDiff_snd.fst)

/-- The derivative of the equations. -/
theorem fderiv_equation (hG : ContDiff ℝ ∞ G) (x e : Ambient r d 0) :
    fderiv ℝ (equation G) x e = Fin.snoc (fderiv ℝ G (x.1, x.2.1) (e.1, e.2.1)) (e.2.2 0) := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_equation hG).differentiable (by simp) x) fun i => ?_
  cases i using Fin.lastCases with
  | last =>
    simp only [equation, Fin.snoc_last]
    show HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)).sub_const 1
  | cast i =>
    simp only [equation, Fin.snoc_castSucc]
    have h1 : HasFDerivAt G (fderiv ℝ G (x.1, x.2.1)) (x.1, x.2.1) :=
      ((hG.differentiable (by simp)) _).hasFDerivAt
    exact hasDerivAt_pi.1 (h1.hasLineDerivAt (e.1, e.2.1)) i

/-- The equations are a local equation of the zero set at each of its points. -/
theorem IsCut.isLocalEquation (h : IsCut I G) {x : Total r d 0} (hx : x ∈ carrier I G) :
    IsLocalEquation (Total.toAmbient '' carrier I G) x.toAmbient (equation G) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  refine ⟨contDiff_equation h.contDiff, fun y => ?_, W, hWo, (hW x).2 hx.2, ?_⟩
  · obtain ⟨u, hu⟩ := h.regular x hx (Fin.init y)
    refine ⟨(u.1, u.2, fun _ => y (Fin.last c)), ?_⟩
    rw [fderiv_equation h.contDiff]
    refine (congrArg₂ Fin.snoc hu rfl).trans ?_
    exact Fin.snoc_init_self y
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨funext fun i => ?_, h2⟩
      cases i using Fin.lastCases with
      | last =>
        have hsum : ∑ a : Fin (0 + 1), y.2.2.1 a = 1 := y.2.2.2
        rw [Fin.sum_univ_one] at hsum
        show Fin.snoc (α := fun _ => ℝ) (G (y.1, y.2.1)) (y.2.2.1 0 - 1) (Fin.last c) = 0
        rw [Fin.snoc_last, hsum, sub_self]
      | cast i =>
        show Fin.snoc (α := fun _ => ℝ) (G (y.1, y.2.1)) (y.2.2.1 0 - 1) i.castSucc = 0
        rw [Fin.snoc_castSucc, hy.1]
        rfl
    · rintro ⟨h1, h2⟩
      have h0 : G (e.1, e.2.1) = 0 := funext fun i => by
        have := congrFun h1 i.castSucc
        rwa [equation, Fin.snoc_castSucc] at this
      have hs : e.2.2 0 - 1 = 0 := by
        have := congrFun h1 (Fin.last c)
        rwa [equation, Fin.snoc_last] at this
      let z : Total r d 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
      exact ⟨⟨z, ⟨h0, (hW z).1 h2⟩, rfl⟩, h2⟩

/-- The zero set is closed over the box. -/
theorem IsCut.mem_of_mem_closure (h : IsCut I G) {x : Total r d 0}
    (hx : x ∈ closure (carrier I G)) (hbox : x.2 ∈ boxFamily I) : x ∈ carrier I G := by
  have hcl : IsClosed {y : Total r d 0 | G (y.1, y.2.1) = 0} :=
    isClosed_eq (h.contDiff.continuous.comp (by unfold HigherBord.Total; fun_prop)) continuous_const
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- The bordism cut out by `G`. -/
def simplex (I : ∀ i : Fin d, IntSimplex (k i) 0)
    (G : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ) (h : IsCut I G) (hdim : c + n = r + d) :
    PBordSimplex r n d k 0 where
  I := I
  M := carrier I G
  subset_box _ hx := hx.2
  isBounded := h.bounded
  isClosed _ hx hbox := h.mem_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded h.bounded
      (fun _ hx hbox => h.mem_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, c + 1, equation G, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).simplexProj_mem hx he, fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    refine ⟨⟨x, hx, rfl⟩, c + 1, equation G, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).cutProj_mem hx i he, fun w hw => ?_⟩
    · rw [finrank_ambient]
      omega
    · obtain ⟨u, hu, hw'⟩ :=
        h.cut i j x hx h1 h2 fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0
      refine ⟨(u.1, u.2, 0), ?_, Prod.ext (funext fun m => ?_)
        (eq_zero_of_mem_simplexDirection_zero hw.2).symm⟩
      · rw [fderiv_equation h.contDiff]
        refine (congrArg₂ Fin.snoc hu rfl).trans (funext fun a => ?_)
        cases a using Fin.lastCases with
        | last => simp
        | cast a => simp
      · exact (hw' m.1 m.2).trans (dif_pos m.2)

/-- A vector is tangent to the zero set exactly when the derivative of `G` kills it. -/
theorem mem_verticalSpace (h : IsCut I G) {x : Total r d 0} (hx : x ∈ carrier I G)
    (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (carrier I G) x ↔ fderiv ℝ G (x.1, x.2.1) u = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' carrier I G := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' carrier I G) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (h.isLocalEquation hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_equation h.contDiff]
  constructor
  · intro hu
    funext i
    have := congrFun hu i.castSucc
    rwa [Fin.snoc_castSucc] at this
  · intro hu
    refine (congrArg₂ Fin.snoc hu rfl).trans (funext fun a => ?_)
    cases a using Fin.lastCases with
    | last => simp
    | cast a => simp

end HigherFusion.LevelBordism

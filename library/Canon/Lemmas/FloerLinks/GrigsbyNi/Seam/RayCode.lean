/-
The top degree of sutured annular homology from a strand code.
-/
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.FloerLinks.GrigsbyNi.Coefficients
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayCircles
import Canon.Lemmas.Khovanov.AnnularCurrentChain
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Khovanov.WeightTransport

/-!
# The top degree of sutured annular homology from a strand code

A plane diagram with `n` numbered meetings with a ray and numbered crossings has an annular code
whose cube in annular degree `n` is the one of its strand code, up to the signs of the order of
the crossings.

## Main result

* `FloerLinks.GrigsbyNi.Seam.IsCode.exists_presents`.
-/

open Diagram Reidemeister KhovanovB Function CircleWeight

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

open StrandCode

/-- The rank of a matrix whose rows vanish off the images of an injective map is the rank of the
square block. -/
theorem rank_eq_rank_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {K : Type*} [Field K] (A : Matrix ι κ K) (g : ι → κ) (hg : Injective g)
    (h : ∀ i j, j ∉ Set.range g → A i j = 0) : A.rank = (A.submatrix id g).rank := by
  classical
  have h1 : A.submatrix id g = A * (Matrix.of fun j i => if j = g i then (1 : K) else 0) := by
    ext i i'
    simp [Matrix.mul_apply]
  have h2 : A = A.submatrix id g * (Matrix.of fun i j => if g i = j then (1 : K) else 0) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, id, mul_ite, mul_one,
      mul_zero]
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i', rfl⟩ := hj
      simp [hg.eq_iff]
    · rw [h i j hj, Finset.sum_eq_zero fun i' _ => if_neg fun e => hj ⟨i', e⟩]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [h2]
    exact Matrix.rank_mul_le_left _ _
  · rw [h1]
    exact Matrix.rank_mul_le_left _ _

/-- The square block is the matrix of the strand code up to signs, so has its rank. -/
theorem rank_eq_of_signs {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {K : Type*}
    [Field K] (B : Matrix κ κ ℤ) (C : Matrix ι ι ℤ) (e : ι ≃ κ) (ε : ι → ℤ)
    (hε : ∀ i, ε i * ε i = 1) (h : ∀ i j, B (e i) (e j) = ε i * ε j * C i j) :
    (B.map fun z => (z : K)).rank = (C.map fun z => (z : K)).rank := by
  let E : Matrix ι ι K := Matrix.diagonal fun i => (ε i : K)
  have hdet : IsUnit E.det := by
    rw [Matrix.det_diagonal]
    refine (Finset.prod_ne_zero_iff.2 fun i _ h0 => ?_).isUnit
    have := congrArg (fun z : ℤ => (z : K)) (hε i)
    simp [h0] at this
  have hEq : (B.map fun z => (z : K)).submatrix e e = E * (C.map fun z => (z : K)) * E := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.map_apply, h, E, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    push_cast
    ring
  rw [← Matrix.rank_submatrix (B.map fun z => (z : K)) e e, hEq,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]

variable {n m : ℕ} {A : AnnularPD} {S : StrandCode n m}

/-- **The top degree of sutured annular homology is the top dimension of the strand code**, when
the two cubes correspond up to signs. -/
theorem finrank_skhWeightPiece_eq (hpl : A.toPD.IsPlanar)
    (e : S.Gen ≃ Σ s : A.toPD.State, A.toPD.Circle s → Bool) (ε : S.Gen → ℤ)
    (hε : ∀ x, ε x * ε x = 1) (hdeg : ∀ x, annularDeg A.toPD.circleOf A.arcSign (e x) = S.deg x)
    (hinc : ∀ x y, CubeCommutes.cubeIncidence A.toPD.circleOf (fun c => A.toPD.edgeOf (c, 0))
        (fun c => A.toPD.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff (e x) (e y) =
      ε x * ε y * CubeCommutes.cubeIncidence S.circ (fun c => S.inSeg (Sum.inr (c, false)))
        (fun c => Sum.inr (c, false)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y)
    (K : Type) [Field K] : Module.finrank K (skhWeightPiece K A n) = S.topDim K := by
  classical
  let e' : S.Gen ≃ EnhancedState A.toPD := e.trans (EnhancedState.equivSigma A.toPD).symm
  have hk : ∀ x, kDegree A (e' x) = S.deg x := fun x => by
    rw [← (isAnnularWeight_arcSign A).kDegree_eq]
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hdeg x
  let f : S.TopGen ≃ {x : EnhancedState A.toPD // kDegree A x = n} :=
    e'.subtypeEquiv fun x => by rw [hk]
  have h1 := finrank_skhWeightPiece_add_two_mul_rank A K (n : ℤ)
  have h2 : ((annularRows A n).map fun z => (z : K)).rank =
      (((annularRows A n).map fun z => (z : K)).submatrix id
        (Subtype.val : {x : EnhancedState A.toPD // kDegree A x = n} → _)).rank := by
    refine rank_eq_rank_submatrix _ Subtype.val Subtype.val_injective fun i j hj => ?_
    rw [Matrix.map_apply, annularRows, Matrix.of_apply, if_neg fun h => hj ⟨⟨j, ?_⟩, rfl⟩]
    · simp
    · rw [h, add_zero, i.2]
  have h3 : (((annularRows A n).submatrix id
      (Subtype.val : {x : EnhancedState A.toPD // kDegree A x = n} → _)).map fun z => (z : K)).rank =
      (S.topMatrix.map fun z => (z : K)).rank := by
    refine rank_eq_of_signs _ _ f (fun x => ε x.1) (fun x => hε x.1) fun x y => ?_
    rw [Matrix.submatrix_apply, annularRows, Matrix.of_apply, id,
      if_pos (by rw [(f x).2, (f y).2, add_zero]), cubeIncidence_eq_of_isPlanar hpl]
    show CubeCommutes.cubeIncidence _ _ _ _ _ ((EnhancedState.equivSigma A.toPD) (e' x.1))
      ((EnhancedState.equivSigma A.toPD) (e' y.1)) = _
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (hinc x.1 y.1)
    exact congrArg₂ (fun μ Δ => CubeCommutes.cubeIncidence A.toPD.circleOf
      (fun c => A.toPD.edgeOf (c, 0)) (fun c => A.toPD.edgeOf (c, 2)) μ Δ (e x.1) (e y.1))
      (funext fun a => funext fun b => funext fun c => mulCoeff_eq_cube a b c)
      (funext fun a => funext fun b => funext fun c => comulCoeff_eq_cube a b c)
  rw [← Matrix.submatrix_map] at h3
  rw [h2, h3] at h1
  rw [StrandCode.topDim, Fintype.card_congr f, ← h1]
  omega

/-- In every state the two ends of either strand through a crossing lie on the circles of the
darts `0` and `2`. -/
theorem dartCircle_branch (D : PD) (s : D.State) (d : D.Dart) :
    (D.dartCircle s (d.1, 0) = D.dartCircle s d ∧
        D.dartCircle s (d.1, 2) = D.dartCircle s (D.opp d)) ∨
      (D.dartCircle s (d.1, 0) = D.dartCircle s (D.opp d) ∧
        D.dartCircle s (d.1, 2) = D.dartCircle s d) := by
  obtain ⟨c, i⟩ := d
  have hsm : ∀ j, D.dartCircle s (c, j) = D.dartCircle s (D.smooth s (c, j)) := fun j =>
    (D.dartCircle_smooth s (c, j)).symm
  have key : ∀ (v b : Bool) (i : ZMod 4), let t := fun j : ZMod 4 =>
      if (decide (j = 1 ∨ j = 3) == v) = b then j + 1 else j - 1
      ((i = 0 ∨ t i = 0) ∧ (i + 2 = 2 ∨ t (i + 2) = 2)) ∨
        ((i + 2 = 0 ∨ t (i + 2) = 0) ∧ (i = 2 ∨ t i = 2)) := by decide
  have hto : ∀ j e : ZMod 4, j = e ∨ (if (decide (j = 1 ∨ j = 3) == D.oddOver c) = s c then j + 1
      else j - 1) = e → D.dartCircle s (c, e) = D.dartCircle s (c, j) := fun j e hje => by
    rcases hje with rfl | hje
    · rfl
    · rw [hsm j, PD.smooth, D.isOver_eq, ← apply_ite (fun a : ZMod 4 => (c, a)), hje]
  rcases key (D.oddOver c) (s c) i with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨hto _ _ a, hto _ _ b⟩
  · exact Or.inr ⟨hto _ _ a, hto _ _ b⟩

variable {k : ℕ} {P : PlaneDiagram k} {α : ℝ} {x : Fin n → Fin k × ℝ}
  {pt : Fin m → Bool → Fin k × ℝ}

/-- An annular code with the meetings of the numbering. -/
theorem IsRayData.exists_annularPD (h : IsRayData P α x pt) :
    ∃ (A : AnnularPD) (o : A.toPD.Orientation) (comp : A.toPD.Dart → Fin k)
      (par : A.toPD.Dart → ℝ) (loop : Fin A.toPD.loops → Fin k) (hn : A.gamma.length = n),
      A.Presents o P ∧ A.toPD.IsMarking o P comp par ∧ Injective loop ∧
      (∀ l t, P (loop l) t ∉ P.crossings) ∧
      (∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) ∧
      ∀ j, IsArcAt A.toPD o P comp par loop (x (Fin.cast hn j))
        (A.toPD.sideEdge (A.gamma.get j)) := by
  classical
  obtain ⟨D, o, comp, par, hm⟩ := PD.exists_marking P
  obtain ⟨eloop⟩ : Nonempty (Fin D.loops ≃ {i : Fin k // ∀ t, P i t ∉ P.crossings}) := by
    rw [hm.2.2.2.2.2.2]
    exact ⟨(Finite.equivFin _).symm⟩
  set loop : Fin D.loops → Fin k := fun l => (eloop l).1
  have hfree : ∀ l t, P (loop l) t ∉ P.crossings := fun l => (eloop l).2
  have hinj : Injective loop := fun a b e => eloop.injective (Subtype.ext e)
  have hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i := fun i hi =>
    ⟨eloop.symm ⟨i, hi⟩, by simp [loop]⟩
  have hside : ∀ j, ∃ σ : D.Side, AnnularPD.IsMeeting ⟨D, [], fun i => i.elim0⟩ o P comp par loop
      (x j).1 (x j).2 σ := by
    intro j
    by_cases hfr : ∀ s, P (x j).1 s ∉ P.crossings
    · refine ⟨.inr (eloop.symm ⟨(x j).1, hfr⟩,
        decide ¬(0 < planeDet (deriv (P (x j).1) (x j).2) (P (x j).1 (x j).2))), ?_, ?_⟩
      · simp [loop]
      · simp
    · push Not at hfr
      obtain ⟨d, hd, hdi, θ, hθ, hs, hf⟩ := PD.IsMarking.exists_arc hm (h.off j) hfr
      refine ⟨.inl (if 0 < planeDet (deriv (P (x j).1) (x j).2) (P (x j).1 (x j).2) then d
        else D.edge d), ?_⟩
      simp only [AnnularPD.IsMeeting]
      split_ifs
      · exact ⟨hd, hdi, θ, hθ, hs, hf⟩
      · rw [D.edge_edge]
        exact ⟨hd, hdi, θ, hθ, hs, hf⟩
  choose σ hσ using hside
  set γ : List D.Side := List.ofFn σ with hγ
  have hlen : γ.length = n := List.length_ofFn
  have hmeet : ∀ j : Fin γ.length, AnnularPD.IsMeeting ⟨D, [], fun i => i.elim0⟩ o P comp par loop
      (x (Fin.cast hlen j)).1 (x (Fin.cast hlen j)).2 (γ.get j) := fun j => by
    have hget : γ.get j = σ (Fin.cast hlen j) := by simp [hγ]; rfl
    rw [hget]
    exact hσ _
  have hmono : StrictMono fun j : Fin γ.length =>
      ‖P (x (Fin.cast hlen j)).1 (x (Fin.cast hlen j)).2‖ := fun a b hab => h.mono hab
  have hall : ∀ i t, (∃ r > 0, P i t = AnnularPD.rayPoint α r) →
      ∃ j : Fin γ.length, SameParam i (x (Fin.cast hlen j)).1 t (x (Fin.cast hlen j)).2 :=
    fun i t hit => by
      obtain ⟨j, hj⟩ := h.hits i t hit
      exact ⟨Fin.cast hlen.symm j, hj⟩
  have hpath := PD.IsMarking.isPuncturePath hm hinj hfree γ α _ _ hmono (fun j => h.ray _) hall
    (fun j => h.transverse _) hmeet
  exact ⟨⟨D, γ, hpath⟩, o, comp, par, loop, hlen,
    ⟨h.avoid, comp, par, loop, hm, ⟨hinj, hfree⟩, α, _, _, hmono, fun j => h.ray _, hall,
      fun j => h.transverse _, fun j => AnnularPD.IsMeeting.of_toPD (hmeet j)⟩,
    hm, hinj, hfree, hloop, fun j => isArcAt_of_isMeeting (hmeet j)⟩

/-- **An annular code with the top degree of the strand code.** -/
theorem IsCode.exists_presents (h : IsRayData P α x pt) (hS : IsCode P x pt S) :
    S.IsBounded ∧ ∃ (A : AnnularPD) (o : A.toPD.Orientation), A.Presents o P ∧
      ∀ (K : Type) [Field K], Module.finrank K (skhWeightPiece K A n) = S.topDim K := by
  classical
  obtain ⟨A, o, comp, par, loop, hn, hA, hm, hl, hfree, hloop, hmeet⟩ := h.exists_annularPD
  obtain ⟨π, φ, hφsurj, hφ, hker, hmark⟩ := hS.exists_arcMap h hm hl hfree hloop
  have harc : A.arcSign = circleWeight φ StrandCode.weight := by
    funext a
    rw [AnnularPD.arcSign, circleWeight, Fintype.sum_sum_type, ← (finCongr hn).sum_comp fun j =>
      if φ (Sum.inl j) = a then StrandCode.weight (Sum.inl j : Node n m) else 0]
    simp only [StrandCode.weight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ite_self,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show A.toPD.sideEdge (A.gamma.get j) = φ (Sum.inl (finCongr hn j)) from
      (hmeet j).unique hm hl hfree (hφ (Sum.inl (finCongr hn j)))]
    rfl
  have hsurj' : ∀ s, Surjective (A.toPD.circleOf s) := A.toPD.circleOf_surjective
  have hweight : ∀ s (C : S.Circle s), circleWeight (A.toPD.circleOf _) A.arcSign
      (CubeRelabel.circleEquiv S.circ A.toPD.circleOf π φ S.circ_surjective hsurj' hφsurj hker s C) =
        circleWeight (S.circ s) StrandCode.weight C := by
    intro s C
    obtain ⟨z, rfl⟩ := S.circ_surjective s C
    rw [harc, WeightedCube.circleWeight_comp]
    refine Finset.sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    rw [CubeRelabel.circleEquiv, CubeRelabel.equivOfSurjective_apply]
    exact (hker s w z).symm
  have hbd : S.IsBounded := fun s C => by
    rw [← hweight]
    exact A.abs_circleWeight_arcSign_le_one _ _
  refine ⟨hbd, A, o, hA, fun K _ => finrank_skhWeightPiece_eq hm.isPlanar
    (CubeRelabel.enhancedEquiv S.circ A.toPD.circleOf π φ S.circ_surjective hsurj' hφsurj hker)
    (fun y => CubeRelabel.reorderSign π y.1) (fun y => CubeRelabel.reorderSign_mul_self π y.1)
    (fun y => ?_) (fun y z => ?_) K⟩
  · symm
    refine Fintype.sum_equiv (CubeRelabel.circleEquiv S.circ A.toPD.circleOf π φ S.circ_surjective
      hsurj' hφsurj hker y.1) _ _ fun C => ?_
    rw [← hweight]
    refine congrArg (fun b => _ * labelSign b) ?_
    show y.2 C = y.2 (Equiv.symm _ (Equiv.toFun _ C))
    exact (congrArg y.2 (Equiv.symm_apply_apply _ C)).symm
  · refine CubeRelabel.cubeIncidence_enhancedEquiv S.circ_surjective hsurj' hφsurj hker _ _ _ _ _ _
      (fun a b c => CubeRelabel.mulCoeff_comm a b c) (fun a b c => CubeRelabel.comulCoeff_comm a b c)
      (fun s c => ?_) (fun s c hc hne => ?_) y z
    · obtain ⟨d, hd, hq, hp⟩ := hmark c
      rw [hq, hp]
      simp only [A.toPD.circleOf_edgeOf, ← hd]
      exact (dartCircle_branch A.toPD _ d).symm
    · obtain ⟨d, hd, hq, hp⟩ := hmark c
      by_contra hne'
      have hu := CubeRelabel.relabelState_update π s c true
      rw [Ne, hker, hp, hq, A.toPD.circleOf_edgeOf, A.toPD.circleOf_edgeOf] at hne
      rw [hker, hu, hp, hq, A.toPD.circleOf_edgeOf, A.toPD.circleOf_edgeOf] at hne'
      rcases hm.isPlanar.circleOf_merge_or_split (CubeRelabel.relabelState π s) (π c)
        (by simpa using hc) with ⟨-, he, -⟩ | ⟨he, -, -⟩
      all_goals simp only [A.toPD.circleOf_edgeOf, ← hd] at he hne hne'
      · rcases dartCircle_branch A.toPD _ d with ⟨h0, h2⟩ | ⟨h0, h2⟩
        · exact hne' ((h2.symm.trans he.symm).trans h0)
        · exact hne' ((h0.symm.trans he).trans h2)
      · rcases dartCircle_branch A.toPD _ d with ⟨h0, h2⟩ | ⟨h0, h2⟩
        · exact hne ((h2.symm.trans he.symm).trans h0)
        · exact hne ((h0.symm.trans he).trans h2)

end FloerLinks.GrigsbyNi.Seam

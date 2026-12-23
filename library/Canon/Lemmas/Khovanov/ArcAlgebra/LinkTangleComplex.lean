/-
The tangle complex of a link diagram in coordinates of enhanced states.
-/
import Canon.Khovanov.ArcAlgebra.Link
import Canon.Khovanov.KhovanovComplex
import Canon.Lemmas.Khovanov.ArcAlgebra.LinkTangleStates
import Canon.Lemmas.Tangle.LinkBracket
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The tangle complex of a link diagram and Khovanov's complex

The vectors of a degree of the complex of a link diagram, seen as a tangle diagram, are the chains
on the enhanced states of one height.  Up to the sign of the shift the differential is Khovanov's.

## Main results

* `KhovanovArc.nonempty_linkTangleComplex_iso`: the isomorphism with Khovanov's complex.
* `KhovanovArc.isZero_tangleComplex_X`: the tangle complex of any code is bounded.
-/

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovB

noncomputable section

namespace KhovanovArc

/-- The value at one vector of a sum of morphisms of graded bimodules is the sum of the values. -/
theorem sum_hom_apply {A B : Type} [Ring A] [Ring B] {𝒜 : ℤ → Submodule ℤ A}
    {ℬ : ℤ → Submodule ℤ B} {G G' : GradedBimodule 𝒜 ℬ ℤ} {ι : Type} (S : Finset ι)
    (f : ι → (G ⟶ G')) (v : G.carrier) : (∑ a ∈ S, f a).1 v = ∑ a ∈ S, (f a).1 v :=
  map_sum (⟨⟨fun g => g.1 v, rfl⟩, fun _ _ => rfl⟩ : (G ⟶ G') →+ G'.carrier) f S

/-- The differential of the complex of a skew cube on one summand. -/
theorem biproductι_comp_totalComplex_d {I : Type} [DecidableEq I] [Fintype I] {B : Type*}
    [Category B] [Preadditive B] [HasFiniteBiproducts B] (V : SkewCube I B) {a b : ℤ}
    (hab : a + 1 = b) (L : {L : Finset I // (L.card : ℤ) = a}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = a} => V.obj L.1) L ≫
        V.totalComplex.d a b =
      ∑ c : {c : I // c ∉ L.1}, V.map L.1 c.1 c.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = b} => V.obj L.1)
          ⟨insert c.1 L.1, (SkewCube.natCast_card_insert c.2 L.2).trans hab⟩ := by
  subst hab
  simp [SkewCube.totalComplex]

/-- The crossings with the 1-resolution in the resolution at `L` are those in `L`. -/
theorem filter_resolutionAt {m n : ℕ} (D : PD (2 * n) (2 * m)) (L : Finset D.Crossing) :
    Finset.univ.filter (fun c => resolutionAt D L c = true) = L :=
  Finset.ext fun c => by simp [resolutionAt]

/-- At a crossing in `L` the resolution is the 1-resolution. -/
theorem resolutionAt_eq_true {m n : ℕ} (D : PD (2 * n) (2 * m)) {L : Finset D.Crossing}
    {c : D.Crossing} (hc : c ∈ L) : resolutionAt D L c = true :=
  decide_eq_true hc

/-- Every resolution is the resolution at a set of crossings. -/
theorem exists_resolutionAt_eq {m n : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) :
    ∃ L, resolutionAt D L = s :=
  ⟨Finset.univ.filter fun c => s c = true, funext fun c => by simp [resolutionAt]⟩

/-- The resolution at a set of crossings determines the set. -/
theorem resolutionAt_injective {m n : ℕ} (D : PD (2 * n) (2 * m)) :
    Function.Injective (resolutionAt D) := fun L L' h => by
  rw [← filter_resolutionAt D L, ← filter_resolutionAt D L', h]

/-- The sign of an edge counts the earlier crossings with the 1-resolution. -/
theorem cubeSign_eq_pow_card {m n : ℕ} (D : PD (2 * n) (2 * m)) (L : Finset D.Crossing)
    (c : D.Crossing) : cubeSign D L c =
      (-1) ^ (Finset.univ.filter fun k => k < c ∧ resolutionAt D L k = true).card :=
  congrArg (fun t => (-1 : ℤ) ^ Finset.card t)
    (Finset.ext fun k => by simp [resolutionAt, and_comm])

/-- The tangle complex is zero outside the degrees from minus to plus the number of crossings. -/
theorem isZero_tangleComplex_X {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation) {i : ℤ}
    (hi : (D.numCrossings : ℤ) < |i|) : IsZero ((tangleComplex D o).X i) := by
  have hx : (D.xCount o : ℤ) ≤ D.numCrossings := by
    have h := (Finset.univ : Finset D.Crossing).card_filter_le fun c : D.Crossing => ∀ i : ZMod 4,
      o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i))
    exact Nat.cast_le.2 (h.trans (Fintype.card_fin _).le)
  have : IsEmpty {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} :=
    ⟨fun L => by
      have h := (Finset.card_le_univ L.1).trans (Fintype.card_fin _).le
      rcases abs_cases i with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hi <;> have := L.2 <;> omega⟩
  refine IsZero.of_iso ?_ (Iso.refl _)
  show IsZero (⨁ fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj L.1)
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun L => isEmptyElim L)

variable (D : Diagram.PD) (o : D.Orientation)

/-- The tangle complex of a link diagram. -/
abbrev linkBimoduleComplex :
    CochainComplex (GradedBimodule (ArcAlgebra.grading 0) (ArcAlgebra.grading 0) ℤ) ℤ :=
  tangleComplex (linkTangle D) (linkTangleOrientation o)

/-- The shift `x` of the complex of a link diagram. -/
abbrev linkXCount : ℕ := (linkTangle D).xCount (linkTangleOrientation o)

/-- The number `y` in the shift of the complex of a link diagram. -/
abbrev linkYCount : ℕ := (linkTangle D).yCount (linkTangleOrientation o)

/-- The generators of the summand at a set of crossings. -/
abbrev LinkGenerator (L : Finset (linkTangle D).Crossing) : Type :=
  Generator (linkTangle D) (resolutionAt (linkTangle D) L)

/-- The sets of crossings of the summands in the degree `i`. -/
abbrev LinkVertex (i : ℤ) : Type :=
  {L : Finset (linkTangle D).Crossing //
    (L.card : ℤ) = i + linkXCount D o}

/-- The summand at one set of crossings in the cube. -/
abbrev linkSummand {i : ℤ} (K : LinkVertex D o i) :
    GradedBimodule (ArcAlgebra.grading 0) (ArcAlgebra.grading 0) ℤ :=
  (tangleCube (linkTangle D) (2 * (linkXCount D o : ℤ) - linkYCount D o)).obj K.1

/-- The projection to the summand at one set of crossings. -/
def linkProj {i : ℤ} (K : LinkVertex D o i) : (linkBimoduleComplex D o).X i ⟶ linkSummand D o K :=
  biproduct.π (linkSummand D o) K

/-- The inclusion of the summand at one set of crossings. -/
def linkIncl {i : ℤ} (K : LinkVertex D o i) : linkSummand D o K ⟶ (linkBimoduleComplex D o).X i :=
  biproduct.ι (linkSummand D o) K

/-- The projection of an included vector to its own summand. -/
theorem linkProj_linkIncl {i : ℤ} (K : LinkVertex D o i) (w : (linkSummand D o K).carrier) :
    (linkProj D o K).1 ((linkIncl D o K).1 w) = w :=
  congrArg (fun f => f.1 w) (biproduct.ι_π_self (linkSummand D o) K)

/-- The projection of an included vector to another summand vanishes. -/
theorem linkProj_linkIncl_ne {i : ℤ} {K K' : LinkVertex D o i} (h : K ≠ K')
    (w : (linkSummand D o K).carrier) : (linkProj D o K').1 ((linkIncl D o K).1 w) = 0 :=
  congrArg (fun f => f.1 w) (biproduct.ι_π_ne (linkSummand D o) h)

/-- A vector is the sum of its parts in the summands. -/
theorem sum_linkIncl_linkProj {i : ℤ} (v : ((linkBimoduleComplex D o).X i).carrier) :
    ∑ K, (linkIncl D o K).1 ((linkProj D o K).1 v) = v := by
  have h := congrArg (fun f => f.1 v) (biproduct.total (f := linkSummand D o (i := i)))
  exact (sum_hom_apply Finset.univ _ v).symm.trans h

/-- The enhanced state of a generator in the degree `i`. -/
def linkState {i : ℤ} (p : Σ K : LinkVertex D o i, LinkGenerator D K.1) :
    EnhancedState D :=
  linkLabel D (resolutionAt (linkTangle D) p.1.1) p.2

/-- The height of the enhanced state of a generator. -/
theorem height_linkState {i : ℤ} (p : Σ K : LinkVertex D o i, LinkGenerator D K.1) :
    (linkState D o p).height = i + linkXCount D o := by
  refine Eq.trans ?_ p.1.2
  exact congrArg Nat.cast (congrArg Finset.card (filter_resolutionAt (linkTangle D) p.1.1))

/-- Different generators have different enhanced states. -/
theorem linkState_injective (i : ℤ) : Function.Injective (linkState D o (i := i)) := by
  rintro ⟨K, u⟩ ⟨K', u'⟩ h
  have hs : resolutionAt (linkTangle D) K.1 = resolutionAt (linkTangle D) K'.1 :=
    congrArg EnhancedState.state h
  obtain rfl : K = K' := Subtype.ext (resolutionAt_injective (linkTangle D) hs)
  exact congrArg (Sigma.mk K)
    ((linkGeneratorEquiv D _).injective (eq_of_heq (EnhancedState.mk.inj h).2))

/-- Every enhanced state of the height of the degree `i` comes from a generator. -/
theorem exists_linkState_eq {i : ℤ} {x : EnhancedState D}
    (hx : x.height = i + linkXCount D o) : ∃ p, linkState D o (i := i) p = x := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨L, rfl⟩ := exists_resolutionAt_eq (linkTangle D) s
  have hL : (L.card : ℤ) = i + linkXCount D o :=
    Eq.trans (congrArg Nat.cast (congrArg Finset.card
      (filter_resolutionAt (linkTangle D) L)).symm) hx
  exact ⟨⟨⟨L, hL⟩, (linkGeneratorEquiv D _).symm ℓ⟩,
    congrArg (EnhancedState.mk _) ((linkGeneratorEquiv D _).apply_symm_apply ℓ)⟩

/-- The chain on the enhanced states of a vector in the degree `i`. -/
def linkChain (i : ℤ) : ((linkBimoduleComplex D o).X i).carrier →+ (EnhancedState D → ℤ) :=
  ∑ p : Σ K : LinkVertex D o i, LinkGenerator D K.1,
    (AddMonoidHom.single (fun _ : EnhancedState D => ℤ) (linkState D o p)).comp
      ((Pi.evalAddMonoidHom (fun _ => ℤ) p.2).comp (linkProj D o p.1).1)

/-- The value of a chain at the enhanced state of a generator. -/
theorem linkChain_linkState {i : ℤ} (v : ((linkBimoduleComplex D o).X i).carrier)
    (p : Σ K : LinkVertex D o i, LinkGenerator D K.1) :
    linkChain D o i v (linkState D o p) = (linkProj D o p.1).1 v p.2 := by
  classical
  simp only [linkChain, AddMonoidHom.finsetSum_apply, Finset.sum_apply]
  refine (Finset.sum_eq_single p (fun q _ hq => ?_) fun h => absurd (Finset.mem_univ p) h).trans
    (Pi.single_eq_same _ _)
  exact Pi.single_eq_of_ne (fun h => hq (linkState_injective D o i h).symm) _

/-- A chain vanishes away from the height of its degree. -/
theorem height_of_linkChain_ne_zero {i : ℤ} {v : ((linkBimoduleComplex D o).X i).carrier}
    {x : EnhancedState D}
    (h : linkChain D o i v x ≠ 0) : x.height = i + linkXCount D o := by
  classical
  by_contra hx
  refine h ?_
  simp only [linkChain, AddMonoidHom.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ => Pi.single_eq_of_ne (fun e => hx ?_) _
  rw [e]
  exact height_linkState D o p

/-- The degree of a chain: the piece of degree `-j` of the tangle complex is the piece of
quantum degree `j + 2 x - y`. -/
theorem mem_deg_iff_linkChain_mem {i j : ℤ} (v : ((linkBimoduleComplex D o).X i).carrier) :
    v ∈ ((linkBimoduleComplex D o).X i).deg (-j) ↔ linkChain D o i v ∈ bracketPiece ℤ D
      (i + linkXCount D o)
      (j + 2 * linkXCount D o - linkYCount D o) := by
  constructor
  · intro hv x hx
    have hh := height_of_linkChain_ne_zero D o hx
    obtain ⟨p, rfl⟩ := exists_linkState_eq D o hh
    rw [linkChain_linkState] at hx
    have hd := (linkProj D o p.1).2.2.2 (-j) v hv p.2 hx
    have hd := (linkLabel_degree D (resolutionAt (linkTangle D) p.1.1) p.2).symm.trans hd
    have := p.1.2
    have : (linkState D o p).height = i + linkXCount D o := hh
    refine ⟨hh, ?_⟩
    simp only [linkState] at *
    omega
  · intro hc
    rw [← sum_linkIncl_linkProj D o v]
    refine AddSubgroup.sum_mem _ fun K _ => (linkIncl D o K).2.2.2 (-j) _ fun u hu => ?_
    have hc' := hc (linkState D o ⟨K, u⟩) (by rwa [linkChain_linkState])
    refine (linkLabel_degree D (resolutionAt (linkTangle D) K.1) u).trans ?_
    have := K.2
    obtain ⟨h₁, h₂⟩ := hc'
    simp only [linkState] at *
    omega

/-- The saddle is the edge map between the summands of the complex. -/
theorem saddleCoeff_eq_edgeIncidence {s t : D.State} {c : D.Crossing} (hs : s c = false)
    (ht : t = Function.update s c true) (v : Generator (linkTangle D) s)
    (w : Generator (linkTangle D) t) :
    saddleCoeff (linkTangle D) s t c v w =
      edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c (linkLabel D s v)
        (linkLabel D t w) := by
  subst ht
  exact saddleCoeff_ofLinkCode D s hs v w

/-- The sign of an edge is Khovanov's sign. -/
theorem cubeSign_eq_edgeSign (L : Finset (linkTangle D).Crossing) (c : D.Crossing) :
    cubeSign (linkTangle D) L c = edgeSign (resolutionAt (linkTangle D) L : D.State) c := by
  exact cubeSign_eq_pow_card (linkTangle D) L c

/-- The differential on the vectors of one summand. -/
theorem linkChain_d_linkIncl {i : ℤ} (K : LinkVertex D o i) (w : (linkSummand D o K).carrier) :
    linkChain D o (i + 1) (((linkBimoduleComplex D o).d i (i + 1)).1 ((linkIncl D o K).1 w)) =
      (((linkXCount D o : ℤ).negOnePow : ℤˣ) : ℤ) •
        differential ℤ D (linkChain D o i ((linkIncl D o K).1 w)) := by
  have hins : ∀ {c : (linkTangle D).Crossing}, c ∉ K.1 →
      ((insert c K.1).card : ℤ) = i + 1 + linkXCount D o := fun hc => by
    rw [Finset.card_insert_of_notMem hc, Nat.cast_succ, K.2]; ring
  have hd : ((linkBimoduleComplex D o).d i (i + 1)).1 ((linkIncl D o K).1 w) =
      (((linkXCount D o : ℤ).negOnePow : ℤˣ) : ℤ) •
        ∑ c : {c : (linkTangle D).Crossing // c ∉ K.1},
          (linkIncl D o ⟨insert c.1 K.1, hins c.2⟩).1
            (cubeSign (linkTangle D) K.1 c.1 •
              saddleMap (linkTangle D) (resolutionAt (linkTangle D) K.1)
                (resolutionAt (linkTangle D) (insert c.1 K.1)) c.1 w) := by
    have h := congrArg (fun f => f.1 w)
      (biproductι_comp_totalComplex_d
        (tangleCube (linkTangle D) (2 * (linkXCount D o : ℤ) - linkYCount D o))
        (show i + linkXCount D o + 1 = i + 1 + linkXCount D o by ring) K)
    exact congrArg (fun v => (((linkXCount D o : ℤ).negOnePow : ℤˣ) : ℤ) • v)
      (h.trans (sum_hom_apply Finset.univ _ w))
  rw [hd, map_zsmul, map_sum]
  congr 1
  funext y
  have hsrc : ∀ x, linkChain D o i ((linkIncl D o K).1 w) x ≠ 0 →
      ∃ u, linkState D o ⟨K, u⟩ = x := by
    intro x hx
    obtain ⟨⟨K', u⟩, rfl⟩ := exists_linkState_eq D o (height_of_linkChain_ne_zero D o hx)
    rw [linkChain_linkState] at hx
    by_cases h : K = K'
    · subst h; exact ⟨u, rfl⟩
    · rw [linkProj_linkIncl_ne D o h w] at hx
      exact absurd rfl hx
  have hdiff : differential ℤ D (linkChain D o i ((linkIncl D o K).1 w)) y =
      ∑ c : D.Crossing, ∑ u : LinkGenerator D K.1,
        edgeSign (resolutionAt (linkTangle D) K.1 : D.State) c * (w u *
          edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c
            (linkLabel D (resolutionAt (linkTangle D) K.1) u) y) := by
    rw [Finset.sum_comm]
    show ∑ x, linkChain D o i ((linkIncl D o K).1 w) x * _ = _
    refine (Finset.sum_of_injOn (fun u => linkState D o ⟨K, u⟩)
      (fun u _ u' _ h => by simpa using linkState_injective D o i h)
      (fun u _ => Finset.mem_univ _) (fun x _ hx => ?_) fun u _ => ?_).symm
    · by_cases h : linkChain D o i ((linkIncl D o K).1 w) x = 0
      · rw [h, zero_mul]
      · exact absurd (hsrc x h) (fun ⟨u, hu⟩ => hx ⟨u, Finset.mem_univ _, hu⟩)
    · rw [linkChain_linkState, linkProj_linkIncl]
      simp only [Matrix.of_apply, Int.cast_id, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  rw [hdiff, Finset.sum_apply]
  refine Finset.sum_of_injOn Subtype.val (fun _ _ _ _ h => Subtype.ext h)
    (fun _ _ => Finset.mem_univ _) (fun c _ hc => ?_) fun c _ => ?_
  · refine Finset.sum_eq_zero fun u _ => ?_
    have hc' : (linkLabel D (resolutionAt (linkTangle D) K.1) u).state c = true :=
      resolutionAt_eq_true (linkTangle D)
        (Classical.not_not.1 fun h => hc ⟨⟨c, h⟩, Finset.mem_univ _, rfl⟩)
    exact (congrArg (edgeSign _ c * ·) ((congrArg (w u * ·)
      (if_neg fun h => Bool.false_ne_true (h.1.symm.trans hc'))).trans (mul_zero _))).trans
        (mul_zero _)
  · refine (congrFun ((congrArg (linkChain D o (i + 1))
      (map_zsmul (linkIncl D o _).1 _ _)).trans (map_zsmul _ _ _)) y).trans ?_
    refine Eq.trans ?_ (Finset.mul_sum _ _ _)
    refine congr (congrArg HMul.hMul (cubeSign_eq_edgeSign D K.1 c.1)) ?_
    by_cases hy : y.state = resolutionAt (linkTangle D) (insert c.1 K.1)
    · obtain ⟨p, rfl⟩ := exists_linkState_eq D o (i := i + 1) (x := y) (by
        refine Eq.trans ?_ (hins c.2)
        unfold EnhancedState.height
        rw [hy]
        exact congrArg Nat.cast (congrArg Finset.card (filter_resolutionAt (linkTangle D) _)))
      obtain ⟨⟨L, hL⟩, u'⟩ := p
      obtain rfl : L = insert c.1 K.1 := resolutionAt_injective (linkTangle D) hy
      refine (linkChain_linkState D o _ _).trans
        ((congrFun (linkProj_linkIncl D o ⟨insert c.1 K.1, hins c.2⟩ _) u').trans ?_)
      show ∑ u : LinkGenerator D K.1, w u * saddleCoeff (linkTangle D)
        (resolutionAt (linkTangle D) K.1)
        (resolutionAt (linkTangle D) (insert c.1 K.1)) c.1 u u' = _
      exact Finset.sum_congr rfl fun u _ => congrArg (w u * ·)
        (saddleCoeff_eq_edgeIncidence D (resolutionAt_eq_false (linkTangle D) c.2)
          (resolutionAt_insert (linkTangle D) K.1 c.1) u u')
    · refine Eq.trans ?_ (Finset.sum_eq_zero fun u _ => ?_).symm
      · by_contra h
        obtain ⟨⟨K', u'⟩, rfl⟩ := exists_linkState_eq D o (height_of_linkChain_ne_zero D o h)
        rw [linkChain_linkState] at h
        exact h (congrFun (linkProj_linkIncl_ne D o (K := ⟨insert c.1 K.1, hins c.2⟩) (K' := K')
          (fun e => hy (congrArg (fun L : LinkVertex D o (i + 1) =>
            resolutionAt (linkTangle D) L.1) e.symm)) _) u')
      · exact (congrArg (w u * ·) (if_neg fun h =>
          hy (h.2.1.trans (resolutionAt_insert (linkTangle D) K.1 c.1).symm))).trans (mul_zero _)

/-- The differential of the tangle complex is Khovanov's, times the sign of the shift. -/
theorem linkChain_d {i : ℤ} (v : ((linkBimoduleComplex D o).X i).carrier) :
    linkChain D o (i + 1) (((linkBimoduleComplex D o).d i (i + 1)).1 v) =
      (((linkXCount D o : ℤ).negOnePow : ℤˣ) : ℤ) •
        differential ℤ D (linkChain D o i v) := by
  rw [← sum_linkIncl_linkProj D o v]
  simp only [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun K _ => linkChain_d_linkIncl D o K _

/-- The numbers of crossings in the shifts are the numbers of negative and positive crossings. -/
theorem xCount_yCount_linkTangle :
    linkXCount D o = (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card ∧
      linkYCount D o =
        (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card := by
  have h := RawPD.yCount_xCount_eq_card_sign_toLinkCode (PD.toRaw (PD.ofLinkCode D))
    (PD.ofLinkCode D).isPlanar_toRaw
    (PD.Orientation.toRaw (D := PD.ofLinkCode D) (linkTangleOrientation o))
  refine ⟨h.2.trans ?_, h.1.trans ?_⟩ <;>
  · refine congrArg Finset.card (@Finset.filter_congr _ _ _ (_) (_) _ fun c _ => ?_)
    rw [RawPD.sign_toLinkCode_eq]
    rfl

/-- The vectors of degree `-j` are the chains of quantum degree `j + 2 x - y`. -/
def linkPieceEquiv (i j : ℤ) :
    ↥(((linkBimoduleComplex D o).X i).deg (-j)) ≃ₗ[ℤ] ↥(bracketPiece ℤ D (i + linkXCount D o)
      (j + 2 * linkXCount D o - linkYCount D o)) :=
  (AddEquiv.ofBijective
    (((linkChain D o i).comp (((linkBimoduleComplex D o).X i).deg (-j)).subtype).codRestrict
      (bracketPiece ℤ D (i + linkXCount D o)
        (j + 2 * linkXCount D o - linkYCount D o))
      fun v => (mem_deg_iff_linkChain_mem D o v.1).1 v.2) <| by
    constructor
    · intro v v' h
      refine Subtype.ext ?_
      rw [← sum_linkIncl_linkProj D o v.1, ← sum_linkIncl_linkProj D o v'.1]
      refine Finset.sum_congr rfl fun K _ => congrArg _ (funext fun u => ?_)
      rw [← linkChain_linkState D o v.1 ⟨K, u⟩, ← linkChain_linkState D o v'.1 ⟨K, u⟩]
      exact congrFun (congrArg Subtype.val h) _
    · intro g
      let v : ((linkBimoduleComplex D o).X i).carrier :=
        ∑ K : LinkVertex D o i, (linkIncl D o K).1 fun u => g.1 (linkState D o ⟨K, u⟩)
      have hv : linkChain D o i v = g.1 := by
        funext x
        by_cases hx : x.height = i + linkXCount D o
        · obtain ⟨⟨K, u⟩, rfl⟩ := exists_linkState_eq D o hx
          have hpr : (linkProj D o K).1 v = fun u => g.1 (linkState D o ⟨K, u⟩) :=
            (map_sum (linkProj D o K).1 (fun K' : LinkVertex D o i =>
              (linkIncl D o K').1 fun u => g.1 (linkState D o ⟨K', u⟩)) Finset.univ).trans
              ((Finset.sum_eq_single K (fun K' _ hK => linkProj_linkIncl_ne D o hK _)
                fun h => absurd (Finset.mem_univ K) h).trans (linkProj_linkIncl D o K _))
          exact (linkChain_linkState D o v _).trans (congrFun hpr u)
        · have h₁ : linkChain D o i v x = 0 :=
            by_contra fun h => hx (height_of_linkChain_ne_zero D o h)
          have h₂ : g.1 x = 0 := by_contra fun h => hx (g.2 x h).1
          rw [h₁, h₂]
      exact ⟨⟨v, (mem_deg_iff_linkChain_mem D o v).2 (hv ▸ g.2)⟩,
        Subtype.ext hv⟩).toIntLinearEquiv

/-- **The complex of a link diagram in one internal degree is Khovanov's complex.** -/
theorem nonempty_linkTangleComplex_iso (j : ℤ) :
    Nonempty (linkTangleComplex D o j ≅ khovanovComplex D o j) := by
  obtain ⟨hx, hy⟩ := xCount_yCount_linkTangle D o
  unfold khovanovComplex
  simp only [← hx, ← hy]
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => LinearEquiv.toModuleIso
    ((linkPieceEquiv D o i j).trans (LinearEquiv.smulOfUnit
      (M := ↥(bracketPiece ℤ D (i + linkXCount D o)
        (j + 2 * linkXCount D o - linkYCount D o)))
      ((linkXCount D o : ℤ) * i).negOnePow))) ?_⟩
  rintro i _ rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
  refine (ModuleComplex.ofPieces_d_apply (differential ℤ D)
    (fun i => bracketPiece ℤ D (i + linkXCount D o)
      (j + 2 * linkXCount D o - linkYCount D o))
    (bracketPiece_condition ℤ D.isPlanar _ _).1 (bracketPiece_condition ℤ D.isPlanar _ _).2
    (i := i) rfl
    (((linkPieceEquiv D o i j).trans (LinearEquiv.smulOfUnit
      ((linkXCount D o : ℤ) * i).negOnePow)) v)).trans ?_
  show differential ℤ D
      (((((linkXCount D o : ℤ) * i).negOnePow : ℤˣ) : ℤ) • linkChain D o i v.1) =
    ((((linkXCount D o : ℤ) * (i + 1)).negOnePow : ℤˣ) : ℤ) •
      linkChain D o (i + 1) (((linkBimoduleComplex D o).d i (i + 1)).1 v.1)
  rw [linkChain_d, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  exact ⟨-((linkXCount D o : ℤ)), by ring⟩

end KhovanovArc

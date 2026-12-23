import Canon.Lemmas.HigherFusion.Ribbon.Framings.GluedParts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.PartExtension
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightLifts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightToFull
import Canon.Lemmas.HigherFusion.Ribbon.Framings.UnfoldedBundles

/-!
# Solid framings without folds come from straightened frames

A chain of isomorphisms of solidly framed constructible bundles over a simplex comes from a chain of
straightened bundles if the framings have no folds, and this can be prescribed over the boundary.
So the map from the straightened bundles to the solidly framed ones without folds is a weak
equivalence in every degree.

## Main results

* `HigherFusion.WalledBundle.SolidChain.exists_straightChain_of_faceRetraction`
* `HigherFusion.rlp_monomorphisms_straightToUnfolded`
* `HigherFusion.isWeakEquivalence_straightToUnfolded`
-/

open CategoryTheory Opposite HigherCat HigherBord Set CobordismProgram.Bisimplicial
open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (face lower simplexMap isSmooth_simplexMap simplexMap_comp)

variable {P : ParameterSpace} {l n q : ℕ}

/-- A chain of straightened bundles is given by the straightening of the first one. -/
theorem ConstructibleBundle.StraightChain.eq_straighten
    (x : ConstructibleBundle.StraightChain P q n) :
    x = x.toChain.straighten (x.isStraightening 0) := by
  obtain ⟨c, K, hK, rfl⟩ : ∃ c : ConstructibleBundle.Chain P q n, ∃ K, ∃ hK :
      (c.bundle 0).IsStraightening K, x = c.straighten hK := ⟨_, x.exists_eq_straighten rfl⟩
  have h (K') (e : K' = K) (hK') : c.straighten hK = c.straighten (K := K') hK' := by
    subst e
    rfl
  exact h _ (ConstructibleBundle.Chain.transport_self hK) _

namespace WalledBundle

/-- A chain of straightened bundles with the solid framings of a given chain consists of a lift of
the tangent functor along this chain and of a straightening of its first bundle. -/
theorem SolidChain.exists_eq_straighten {s : SolidChain P q n}
    {x : ConstructibleBundle.StraightChain P q n} {hx}
    (h : SolidChain.mk x.toChain.shape x.solidFraming hx = s) :
    ∃ (τ : s.chain.TangentLift) (K : _) (hK : (τ.lift 0).framed.IsStraightening K),
      x = (ConstructibleBundle.Chain.equivTangentLift.symm ⟨s.chain, τ⟩).straighten hK ∧
        hK.solidFraming = s.framing.framing 0 := by
  subst h
  exact ⟨(ConstructibleBundle.Chain.equivTangentLift x.toChain).2, x.straight 0,
    x.isStraightening 0, x.eq_straighten, rfl⟩

/-- The lift over the parameters `P` given by one over `Q`. -/
def Chain.TangentLift.pull {Q : ParameterSpace} {c : Chain Q q n} (τ : c.TangentLift)
    (g : P.Point → Q.Point) (hg : IsSmooth g) : (c.pull g hg).TangentLift :=
  (ConstructibleBundle.Chain.equivTangentLift
    ((ConstructibleBundle.Chain.equivTangentLift.symm ⟨c, τ⟩).pull g hg)).2

/-- Straightened chains over one chain are equal if their lifts and the straightenings of their
first bundles are. -/
theorem Chain.TangentLift.straighten_congr {c : Chain P q n} {τ τ' : c.TangentLift} (h : τ = τ')
    {K K'} (hK : (τ.lift 0).framed.IsStraightening K) (hK' : (τ'.lift 0).framed.IsStraightening K')
    (e : K = K') : (ConstructibleBundle.Chain.equivTangentLift.symm ⟨c, τ⟩).straighten hK =
      (ConstructibleBundle.Chain.equivTangentLift.symm ⟨c, τ'⟩).straighten hK' := by
  subst h e
  rfl

/-- A solid framing of a chain of isomorphisms is determined by that of the first bundle. -/
theorem Chain.SolidFraming.ext_zero {c : Chain P q n} {φ φ' : c.SolidFraming}
    (h : φ.framing 0 = φ'.framing 0) : φ = φ' := by
  refine SolidFraming.ext (funext fun a => WalledBundle.SolidFraming.ext (funext fun j =>
    funext fun x => ?_))
  by_cases hx : x ∈ ((c.bundle a).unzip j).tangents
  · obtain ⟨L, hL, -⟩ := (c.isLinkMap a 0 j).submersion x.1 hx.1 (mem_overCube hx.1)
    rw [φ.iso a 0 j x hx L hL, φ'.iso a 0 j x hx L hL, h]
  · exact (((φ.framing a).isTangentMap j).eq_zero x hx).trans
      (((φ'.framing a).isTangentMap j).eq_zero x hx).symm

/-- The frames of a lift along a chain of isomorphisms are those of the first bundle, up to the
homotopies of frames. -/
theorem Chain.TangentLift.isTransport {c : Chain P q n} (τ : c.TangentLift) :
    c.IsTransport univ (fun a j => τ.homotopy a 0 j) fun a => (τ.lift a).frame where
  continuousOn a j := (τ.isFrameHomotopy a 0 j).continuousOn.mono fun z hz =>
    ⟨⟨hz.1.1, mem_overCube hz.1.1⟩, hz.2⟩
  det_pos a j w hw _ t := by
    have hd : Continuous fun t => (τ.homotopy a 0 j w t).det :=
      ((τ.isFrameHomotopy a 0 j).continuousOn.comp_continuous (f := fun t : I => (w, t))
        (by fun_prop) fun t => ⟨⟨hw, mem_overCube hw⟩, trivial⟩).matrix_det
    by_contra ht
    obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge hd ⟨t, not_lt.1 ht⟩
      ⟨1, ((τ.isFrameHomotopy a 0 j).det_pos w hw (mem_overCube hw) 1 one_pos).le⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (τ.isUnit_homotopy hw t')).ne_zero ht'
  apply_one a j w hw _ := (τ.isFrameHomotopy a 0 j).frame_one w hw (mem_overCube hw)
  apply_zero j w hw _ := funext (τ.refl 0 j w hw)
  continuousOn_frame a j := ((τ.lift a).isFraming j).continuousOn.mono fun w hw => hw.1
  frame_eq a j x hx _ L hL := by
    obtain ⟨L', hL', hLF⟩ :=
      (τ.isFrameHomotopy a 0 j).hasFDerivWithinAt x.1 hx.1 (mem_overCube hx.1)
    exact (congrArg _ (hL.unique_on hL' hx.2)).trans (hLF x.2 hx.2)

/-- Frames belong to each other along a chain over a finite union of closed sets of parameters if
they do so after maps of the parameters that leave the points of these sets where they are. -/
theorem Chain.IsTransport.of_pull {c : Chain P q n}
    {J : ∀ (a : Fin (q + 1)) (j : Fin (n + 1)),
      (P.prod (cube j)).Points ((c.bundle a).unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ}
    {M : ∀ (a : Fin (q + 1)) (j : Fin (n + 1)), (P.prod (cube j)).Points
      ((c.bundle a).unzip j).dim → Matrix (Fin 3) (Fin ((c.bundle a).unzip j).dim) ℝ}
    {ι : Type*} [Finite ι] {A : ι → Set P.Point} (hA : ∀ i, IsClosed (A i))
    {g : ι → P.Point → P.Point} (hg : ∀ i, IsSmooth (g i)) (hfix : ∀ i, ∀ x ∈ A i, g i x = x)
    (h : ∀ i, (c.pull (g i) (hg i)).IsTransport univ (fun a j w => J a j (w.1, g i w.2.1, w.2.2))
      fun a j w => M a j (w.1, g i w.2.1, w.2.2)) :
    c.IsTransport (⋃ i, A i) J M := by
  have key {p : P.Point} (hp : p ∈ ⋃ i, A i) : ∃ i p', g i p' = p :=
    (mem_iUnion.1 hp).imp fun i hi => ⟨p, hfix i p hi⟩
  have hT (i : ι) {N j : ℕ} (w : (P.prod (cube j)).Points N) (hw : w.2.1 ∈ A i) :
      (w.1, g i w.2.1, w.2.2) = w := Prod.ext rfl (Prod.ext (hfix i _ hw) rfl)
  refine ⟨fun a j => ?_, fun a j w hw hwA => ?_, fun a j w hw hwA => ?_, fun j w hw hwA => ?_,
    fun a j => ?_, fun a j x hx hxA L hL => ?_⟩
  · refine (continuousOn_inter_iUnion (S := Prod.fst ⁻¹' ((c.bundle a).unzip j).space)
      (C := fun i => {z : _ × I | z.1.2.1 ∈ A i}) (fun i => (hA i).preimage (by fun_prop))
      fun i => ?_).mono fun z hz => ⟨hz.1.1, by simpa using hz.1.2⟩
    refine (((h i).continuousOn a j).mono fun z hz => ?_).congr fun z hz => ?_
    · exact ⟨⟨(congrArg (· ∈ ((c.bundle a).unzip j).space) (hT i z.1 hz.2)).mpr hz.1, trivial⟩,
        trivial⟩
    · exact congrArg (J a j · z.2) (hT i z.1 hz.2).symm
  · obtain ⟨y, p, v⟩ := w
    obtain ⟨i, p', rfl⟩ := key hwA
    exact (h i).det_pos a j (y, p', v) hw trivial
  · obtain ⟨y, p, v⟩ := w
    obtain ⟨i, p', rfl⟩ := key hwA
    exact (h i).apply_one a j (y, p', v) hw trivial
  · obtain ⟨y, p, v⟩ := w
    obtain ⟨i, p', rfl⟩ := key hwA
    exact (h i).apply_zero j (y, p', v) hw trivial
  · refine (continuousOn_inter_iUnion (S := ((c.bundle a).unzip j).space)
      (C := fun i => {w | w.2.1 ∈ A i}) (fun i => (hA i).preimage (by fun_prop))
      fun i => ?_).mono fun w hw => ⟨hw.1, by simpa using hw.2⟩
    refine (((h i).continuousOn_frame a j).mono fun w hw => ?_).congr fun w hw => ?_
    · exact ⟨(congrArg (· ∈ ((c.bundle a).unzip j).space) (hT i w hw.2)).mpr hw.1, trivial⟩
    · exact congrArg (M a j) (hT i w hw.2).symm
  · obtain ⟨⟨y, p, v⟩, u⟩ := x
    obtain ⟨i, p', rfl⟩ := key hxA
    exact (h i).frame_eq a j ((y, p', v), u) hx trivial L hL

/-- **Extension of chains from the boundary.**  Compatible chains of straightened bundles over the
images of a chain of solidly framed bundles under the retractions onto proper faces come from one
over this chain, if the solid framings have no folds. -/
theorem SolidChain.exists_straightChain_of_faceRetraction (s : SolidChain (simplex l) q n)
    (hs : (s.framing.framing 0).IsUnfolded)
    {x : FaceRetraction l → ConstructibleBundle.StraightChain (simplex l) q n}
    {hx : ∀ α a, ((x α).toChain.shape.bundle a).HasConstructibleLinks}
    (h : ∀ α, SolidChain.mk (x α).toChain.shape (x α).solidFraming (hx α) =
      s.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _))
    (hh : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (x α).pull (simplexMap γ.1.toOrderHom) (isSmooth_simplexMap _) = x γ) :
    ∃ (z : ConstructibleBundle.StraightChain (simplex l) q n) (hz : _),
      SolidChain.mk z.toChain.shape z.solidFraming hz = s ∧
        ∀ α, z.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _) = x α := by
  choose τ K hK hxK hKG using fun α => SolidChain.exists_eq_straighten (h α)
  have hc (α γ : FaceRetraction l) (e : γ.1 ≫ α.1 = γ.1) :
      (∀ (a : Fin (q + 1)) (j : Fin (n + 1))
        (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle a).unzip j).dim),
          ((τ α).lift a).frame j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2) =
            ((τ γ).lift a).frame j w) ∧
      (∀ (i j : Fin (n + 1)) (h : i ≤ j)
        (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle 0).unzip j).dim),
          ((τ α).lift 0).homotopy i j h (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2) =
            ((τ γ).lift 0).homotopy i j h w) ∧
      (∀ (a : Fin (q + 1)) (j : Fin (n + 1))
        (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle a).unzip j).dim),
          (τ α).homotopy a 0 j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2) =
            (τ γ).homotopy a 0 j w) ∧
      ∀ (j : Fin (n + 1))
        (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle 0).unzip j).dim),
          K α j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2) = K γ j w := by
    have e₁ := hh α γ e
    rw [hxK α, hxK γ] at e₁
    obtain ⟨h₁, h₂, h₃⟩ := Chain.heq_of_framed_eq (congrArg (·.toChain) e₁)
    refine ⟨fun a j w => congrFun (eq_of_heq (h₁ a j)) w, fun i j h w =>
      congrFun (eq_of_heq (h₂ 0 i j h)) w, fun a j w => congrFun (eq_of_heq (h₃ a 0 j)) w,
        fun j w => ?_⟩
    have h₄ := congrFun (eq_of_heq (ConstructibleBundle.StraightChain.mk.inj e₁).2) 0
    have h₅ (α) := ConstructibleBundle.Chain.transport_self
      (c := ConstructibleBundle.Chain.equivTangentLift.symm ⟨_, τ α⟩) (b := 0) (hK α)
    exact (congrFun (congrFun (h₅ α) j) _).symm.trans
      ((congrFun (congrFun h₄ j) w).trans (congrFun (congrFun (h₅ γ) j) w))
  -- the matrices over the boundary
  let uM (α : FaceRetraction l) (y : ExtSimplex l) (a : Fin (q + 1)) (j : Fin (n + 1))
      (v : (Fin ((s.chain.bundle a).unzip j).dim → ℝ) × (cube j).Point) :
      Matrix (Fin 3) (Fin ((s.chain.bundle a).unzip j).dim) ℝ :=
    ((τ α).lift a).frame j (v.1, y, v.2)
  let uH (α : FaceRetraction l) (y : ExtSimplex l) (i j : Fin (n + 1)) (h : i ≤ j)
      (v : (Fin ((s.chain.bundle 0).unzip j).dim → ℝ) × (cube j).Point) :=
    ((τ α).lift 0).homotopy i j h (v.1, y, v.2)
  let uJ (α : FaceRetraction l) (y : ExtSimplex l) (a : Fin (q + 1)) (j : Fin (n + 1))
      (v : (Fin ((s.chain.bundle a).unzip j).dim → ℝ) × (cube j).Point) :=
    (τ α).homotopy a 0 j (v.1, y, v.2)
  let uK (α : FaceRetraction l) (y : ExtSimplex l) (j : Fin (n + 1))
      (v : (Fin ((s.chain.bundle 0).unzip j).dim → ℝ) × (cube j).Point) :=
    K α j (v.1, y, v.2)
  obtain ⟨M, hM⟩ := FaceRetraction.exists_glue (u := uM) fun α γ e y => by
    funext a j v
    exact (hc α γ e).1 a j (v.1, y, v.2)
  obtain ⟨H, hH⟩ := FaceRetraction.exists_glue (u := uH) fun α γ e y => by
    funext i j h v
    exact (hc α γ e).2.1 i j h (v.1, y, v.2)
  obtain ⟨J, hJ⟩ := FaceRetraction.exists_glue (u := uJ) fun α γ e y => by
    funext a j v
    exact (hc α γ e).2.2.1 a j (v.1, y, v.2)
  obtain ⟨L, hL⟩ := FaceRetraction.exists_glue (u := uK) fun α γ e y => by
    funext j v
    exact (hc α γ e).2.2.2 j (v.1, y, v.2)
  let g (α : FaceRetraction l) : (simplex l).Point → (simplex l).Point :=
    simplexMap α.1.toOrderHom
  have hg (α) : IsSmooth (g α) := isSmooth_simplexMap _
  have hgg (α y) : g α (g α y) = g α y := by
    have e : α.1.toOrderHom.comp α.1.toOrderHom = α.1.toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom α.2.1
    exact (congrFun (simplexMap_comp _ _) y).symm.trans (congrArg (simplexMap · y) e)
  let A (α : FaceRetraction l) : Set (simplex l).Point := {y | g α y = y}
  have hA (α) : IsClosed (A α) := isClosed_eq (hg α).continuous continuous_id
  have hA' : IsClosed (⋃ α, A α) := isClosed_iUnion_of_finite hA
  have hgA (α y) : g α y ∈ ⋃ α, A α := mem_iUnion.2 ⟨α, hgg α y⟩
  have hMτ (α a) (j : Fin (n + 1))
      (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle a).unzip j).dim) :
      M (g α w.2.1) a j (w.1, w.2.2) = ((τ α).lift a).frame j w :=
    (congrFun (congrFun (congrFun (hM α _ (hgg α w.2.1)) a) j) _).trans ((hc α α α.2.1).1 a j w)
  have hHτ (α) (i j : Fin (n + 1)) (h : i ≤ j)
      (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle 0).unzip j).dim) :
      H (g α w.2.1) i j h (w.1, w.2.2) = ((τ α).lift 0).homotopy i j h w :=
    (congrFun (congrFun (congrFun (congrFun (hH α _ (hgg α w.2.1)) i) j) h) _).trans
      ((hc α α α.2.1).2.1 i j h w)
  have hJτ (α a) (j : Fin (n + 1))
      (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle a).unzip j).dim) :
      J (g α w.2.1) a j (w.1, w.2.2) = (τ α).homotopy a 0 j w :=
    (congrFun (congrFun (congrFun (hJ α _ (hgg α w.2.1)) a) j) _).trans
      ((hc α α α.2.1).2.2.1 a j w)
  have hLτ (α) (j : Fin (n + 1))
      (w : ((simplex l).prod (cube j)).Points ((s.chain.bundle 0).unzip j).dim) :
      L (g α w.2.1) j (w.1, w.2.2) = K α j w :=
    (congrFun (congrFun (hL α _ (hgg α w.2.1)) j) _).trans ((hc α α α.2.1).2.2.2 j w)
  let D : (s.chain.bundle 0).FrameData :=
    ⟨fun j w => M w.2.1 0 j (w.1, w.2.2), fun i j h w => H w.2.1 i j h (w.1, w.2.2),
      fun j w => L w.2.1 j (w.1, w.2.2)⟩
  have hD : D.IsStraight (s.framing.framing 0) (⋃ α, A α) := by
    refine .of_pull hA hg (fun α x hx => hx) fun α => ?_
    have e : D.pull (g α) (hg α) = ⟨((τ α).lift 0).frame, ((τ α).lift 0).homotopy, K α⟩ :=
      WalledBundle.FrameData.ext (funext fun j => funext fun w => hMτ α 0 j w)
        (funext fun i => funext fun j => funext fun h => funext fun w => hHτ α i j h w)
        (funext fun j => funext fun w => hLτ α j w)
    rw [e]
    exact (congrArg (FrameData.IsStraight _ · univ) (hKG α)).mp (TangentLift.isStraight _ (hK α))
  obtain ⟨D', hD', hDD⟩ := FrameData.exists_isStraight hs hA' hD
  have hT : s.chain.IsTransport (⋃ α, A α) (fun a j w => J w.2.1 a j (w.1, w.2.2))
      fun a j w => M w.2.1 a j (w.1, w.2.2) := by
    refine .of_pull hA hg (fun α x hx => hx) fun α => ?_
    exact (congrArg₂ ((s.chain.pull (g α) (hg α)).IsTransport univ)
      (funext fun a => funext fun j => funext fun w => hJτ α a j w)
      (funext fun a => funext fun j => funext fun w => hMτ α a j w)).mpr (τ α).isTransport
  obtain ⟨J', M', hT', hM0, hJM⟩ := hT.exists_extension hA' (N := hD'.lift.frame)
    (fun j => (hD'.lift.isFraming j).continuousOn)
    fun j w hw hwA => (indicator_of_mem hw _).trans (hDD j w hw hwA).1
  obtain ⟨ρ, hρ, hρM⟩ := hT'.exists_tangentLift (τ := hD'.lift) fun j w _ => by rw [hM0]
  have hρ' (τ₀ : (s.chain.bundle 0).TangentLift) (e : τ₀ = hD'.lift) :
      ∃ hK₀ : τ₀.framed.IsStraightening fun j =>
        ((s.chain.bundle 0).unzip j).space.indicator (D'.straight j),
          hK₀.solidFraming = s.framing.framing 0 := by
    subst e
    exact ⟨hD'.isStraightening, hD'.solidFraming_isStraightening⟩
  obtain ⟨hK₀, hKG₀⟩ := hρ' _ hρ
  let z := (ConstructibleBundle.Chain.equivTangentLift.symm ⟨s.chain, ρ⟩).straighten hK₀
  refine ⟨z, s.hasConstructibleLinks, ?_, fun α => ?_⟩
  · have h (K') (e : K' = fun j => ((s.chain.bundle 0).unzip j).space.indicator (D'.straight j))
        (hK' : (ρ.lift 0).framed.IsStraightening K') :
        hK'.solidFraming = s.framing.framing 0 := by
      subst e
      exact hKG₀
    exact congrArg (fun φ => SolidChain.mk s.chain φ s.hasConstructibleLinks)
      (Chain.SolidFraming.ext_zero (φ := z.solidFraming)
        (h (z.straight 0) (ConstructibleBundle.Chain.transport_self hK₀) (z.isStraightening 0)))
  · have hρα : ρ.pull (g α) (hg α) = τ α := by
      refine Chain.TangentLift.ext_of_eqOn (fun a j w hw => ?_) (fun a j w hw => ?_)
        fun i j h w hw hi => ?_
      · exact (hρM a j _ hw).1.trans ((hJM a j _ hw (hgA α _)).2.trans (hMτ α a j w))
      · exact (hρM a j _ hw).2.trans ((hJM a j _ hw (hgA α _)).1.trans (hJτ α a j w))
      · refine (congrFun (congrArg (fun τ => TangentLift.homotopy τ i j h) hρ) _).trans ?_
        refine (indicator_of_mem (s := {w ∈ ((s.chain.bundle 0).unzip j).space | w.2.2 ∈ face i j})
          ⟨hw, hi⟩ _).trans ?_
        exact ((hDD j _ hw (hgA α _)).2.2 i h hi).trans (hHτ α i j h w)
    have hKα : (fun j w => ((s.chain.bundle 0).unzip j).space.indicator (D'.straight j)
        (w.1, g α w.2.1, w.2.2)) = K α := by
      funext j w
      by_cases hw : (w.1, g α w.2.1, w.2.2) ∈ ((s.chain.bundle 0).unzip j).space
      · exact (indicator_of_mem hw _).trans ((hDD j _ hw (hgA α _)).2.1.trans (hLτ α j w))
      · exact (indicator_of_notMem hw _).trans ((hK α).eq_zero j w hw).symm
    exact (Chain.TangentLift.straighten_congr hρα (hK₀.pull (hg α)) (hK α) hKα).trans (hxK α).symm

end WalledBundle

/-- **Solid framings without folds come from straightened frames**, also with given ones over a part
of the parameters. -/
theorem rlp_monomorphisms_straightToUnfolded (N A : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp ((straightToUnfolded.app N).app A) := by
  refine FaceRetraction.rlp_monomorphisms_of_extension fun l y x hx hxx => ?_
  obtain ⟨z, hz, hzy, hzx⟩ := WalledBundle.SolidChain.exists_straightChain_of_faceRetraction
    (x := fun α => (x α).1) (hx := fun α => (x α).2) y.1 (y.2 0)
    (fun α => congrArg Subtype.val (hx α)) fun α γ e => congrArg Subtype.val (hxx α γ e)
  exact ⟨⟨z, hz⟩, Subtype.ext hzy, fun α => Subtype.ext (hzx α)⟩

/-- The straightened constructible bundles are the solidly framed ones without folds, up to weak
equivalence. -/
theorem isWeakEquivalence_straightToUnfolded (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight straightToUnfolded diag).app N) :=
  isWeakEquivalence_diag_map _ fun A =>
    isWeakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_straightToUnfolded N A)

end HigherFusion

end

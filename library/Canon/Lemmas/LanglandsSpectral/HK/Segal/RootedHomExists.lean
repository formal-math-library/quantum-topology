import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootCover

/-!
# Morphisms of chains with roots from morphisms to the parts

Into a chain covered by an inner part and by parts with colours as outputs a morphism of chains
lifts to the roots when its composites to the parts do.

## Main results

* `LanglandsSpectral.exists_rootFamily`
* `LanglandsSpectral.exists_rootedHom_of_parts`
-/

noncomputable section

universe u w v

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A B Q : RootedGlobalChain.{u, w} L}

/-- The maps of the line at cuts of a composite are the composites. -/
theorem lineMap_comp (h : GlobalChain.Hom A.chain B.chain)
    (h' : GlobalChain.Hom B.chain Q.chain) {w : GlobalChain.Hom A.chain Q.chain}
    (hw : GlobalChain.Hom.comp h h' = w) {D : GlobalCut A.chain.operation}
    {E : GlobalCut B.chain.operation} {c : GlobalCut Q.chain.operation}
    (h₁ : D.1 ≤ E.1.lift h.operation) (h₂ : E.1 ≤ c.1.lift h'.operation)
    (h₃ : D.1 ≤ c.1.lift w.operation) (z : A.lineModule D) :
    RootedGlobalChain.lineMap h' h₂ (RootedGlobalChain.lineMap h h₁ z) =
      RootedGlobalChain.lineMap w h₃ z := by
  subst hw
  exact (L.map_comp _ _ _).symm.trans
    (DFunLike.congr_fun (congrArg L.map (GlobalChain.cutMap_comp h h' h₃ h₁ h₂).symm) z)

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, w} L} {ι : Type v}
  {B₀ : ι → RootedColourChain.{u, w} k H X} {v' : B ⟶ Q}
  {vc' : ∀ b, RootedCrossChain χ B (B₀ b)}

/-- Maps of roots compatible with the parts exist. -/
theorem exists_rootFamily (hχ : IsDetRatio χ)
    (hcov : IsCutCover v'.chain fun b => (vc' b).chain)
    (hv' : Function.Bijective v'.chain.map.hom.toRingHom)
    (hvc' : ∀ b, Function.Bijective (vc' b).chain.map.hom.toRingHom)
    (h : GlobalChain.Hom A.chain B.chain) (v : A ⟶ Q)
    (hv : GlobalChain.Hom.comp h v'.chain = v.chain)
    (t : ∀ b D, ((vc' b).chain.precomp h).RootRatio D →ₛₗ[
      ((vc' b).chain.precomp h).map.hom.toRingHom] (B₀ b).rootModule D)
    (ht : ∀ b D, Submodule.span (B₀ b).colourChain.chain.algebra (Set.range (t b D)) = ⊤)
    (htsq : ∀ b D, ((vc' b).chain.precomp h).RootSquaresTo (t b D) ((B₀ b).square D)
      (χ ((vc' b).chain.precomp h) D))
    (htm : ∀ b {D₁ D₂ D₃} (hs : RootSet.IsSplit D₁ D₂ D₃) u₁ u₂,
      t b D₃ (((vc' b).chain.precomp h).composeRatio hs u₁ u₂) =
        (B₀ b).point.mul hs (t b D₁ u₁ ⊗ₜ t b D₂ u₂)) :
    ∃ r : RootFamily A B h, (∀ c, IsRootMap h r c) ∧
      (∀ {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
        {d : GlobalCut Q.chain.operation} (e : D = c.lift h.operation)
        (e₁ : c = d.lift v'.chain.operation) (e₂ : D = d.lift v.chain.operation)
        (x : A.rootModule D), v'.rootMap e₁ (r e x) = v.rootMap e₂ x) ∧
      ∀ b D, StepAt (vc' b) (t b) r D := by
  classical
  let Q' : RootFamily A B h → GlobalCut B.chain.operation → Prop := fun r c =>
    ∀ {D : GlobalCut A.chain.operation} {d : GlobalCut Q.chain.operation}
      (e : D = c.lift h.operation) (e₁ : c = d.lift v'.chain.operation)
      (e₂ : D = d.lift v.chain.operation) (x : A.rootModule D),
      v'.rootMap e₁ (r e x) = v.rootMap e₂ x
  let S' : RootFamily A B h → GlobalCut B.chain.operation → Prop := fun r c =>
    ∀ b D, D.before.inputs = ∅ → (vc' b).chain.cutAfter D = c → StepAt (vc' b) (t b) r D
  suffices ∀ n, ∃ r : RootFamily A B h, ∀ c : GlobalCut B.chain.operation,
      c.1.inputs.ncard < n → IsRootMap h r c ∧ Q' r c ∧ S' r c by
    obtain ⟨r, hr⟩ := this (Nat.card (Fin B.chain.operation.src.points.index.card) + 1)
    replace hr := fun c => hr c (Nat.lt_succ_of_le (Set.ncard_le_card _))
    refine ⟨r, fun c => (hr c).1, fun e e₁ e₂ x => (hr _).2.1 e e₁ e₂ x, fun b D => ?_⟩
    by_cases hD : D.before.inputs = ∅
    · exact (hr _).2.2 b D hD rfl
    obtain ⟨D₁, D₃, hs, h₁, h₃⟩ := exists_initial_split D (Set.nonempty_iff_ne_empty.2 hD)
    exact isStep_of_split (ht b) (htm b) hs (hr _).1 ((hr _).2.2 b D₁ h₁ rfl)
      ((hr _).2.2 b D₃ h₃ rfl)
  intro n
  induction n with
  | zero => exact ⟨fun _ => 0, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    -- The maps at a cut of size `n` from the maps below it.
    have ext : ∀ c : GlobalCut B.chain.operation, c.1.inputs.ncard = n →
        ∃ m : ∀ {D : GlobalCut A.chain.operation}, D = c.lift h.operation →
            A.rootModule D →ₛₗ[h.map.hom.toRingHom] B.rootModule c,
          (∀ {D} (e : D = c.lift h.operation),
            Submodule.span B.chain.algebra (Set.range (m e)) = ⊤ ∧
              ∀ x y, RootedGlobalChain.lineMap h (congrArg Subtype.val e).le (A.square D x y) =
                B.square c (m e x) (m e y)) ∧
          (∀ {D : GlobalCut A.chain.operation} {d : GlobalCut Q.chain.operation}
            (e : D = c.lift h.operation) (e₁ : c = d.lift v'.chain.operation)
            (e₂ : D = d.lift v.chain.operation) (x : A.rootModule D),
            v'.rootMap e₁ (m e x) = v.rootMap e₂ x) ∧
          ∀ b D, D.before.inputs = ∅ → ∀ e : (vc' b).chain.cutAfter D = c,
            IsStep (vc' b) h D (t b D) (r (cutBefore_precomp (vc' b).chain h D))
              ((B.rootCast e.symm).comp (m ((cutAfter_precomp (vc' b).chain h D).trans
                (congrArg (GlobalCut.lift h.operation) e)))) := by
      intro c hc
      rcases hcov.cases c with ⟨d, rfl⟩ | ⟨b, D₀, hD₀, rfl⟩
      · have hop : ∀ {D : GlobalCut A.chain.operation},
            D = (d.lift v'.chain.operation).lift h.operation → D = d.lift v.chain.operation :=
          fun e => e.trans ((Subtype.ext (d.1.lift_comp h.operation v'.chain.operation).symm).trans
            (congrArg (fun w : GlobalChain.Hom A.chain Q.chain => d.lift w.operation) hv))
        have hσ : ∀ z, v.chain.map.hom.toRingHom z =
            v'.chain.map.hom.toRingHom (h.map.hom.toRingHom z) := fun z =>
          congrArg (fun w : GlobalChain.Hom A.chain Q.chain => w.map.hom.toRingHom z) hv.symm
        have hj := bijective_of_span_range hv' _
          (v'.span_range_rootMap (D := d.lift v'.chain.operation) (c := d) rfl)
        have hinv := Function.surjInv_eq hj.2
        let m : ∀ {D : GlobalCut A.chain.operation},
            D = (d.lift v'.chain.operation).lift h.operation →
              A.rootModule D →ₛₗ[h.map.hom.toRingHom] B.rootModule (d.lift v'.chain.operation) :=
          fun {_} e =>
            { toFun := fun x => Function.surjInv hj.2 (v.rootMap (hop e) x)
              map_add' := fun x y => hj.1 (by rw [map_add (v'.rootMap rfl), hinv, hinv, hinv,
                map_add])
              map_smul' := fun z x => hj.1 (by
                rw [map_smulₛₗ (v'.rootMap rfl), hinv, hinv, map_smulₛₗ (v.rootMap _), hσ]) }
        have hm : ∀ {D} (e : D = (d.lift v'.chain.operation).lift h.operation) (x),
            v'.rootMap rfl (m e x) = v.rootMap (hop e) x := fun e x => hinv _
        refine ⟨m, fun {D} e => ⟨Submodule.eq_top_iff'.2 fun z => ?_, fun x y => ?_⟩,
          fun {D d'} e e₁ e₂ x => ?_, fun b D hD e => absurd e (hcov.ne_lift hD d)⟩
        · have key : ∀ y ∈ Submodule.span Q.chain.algebra (Set.range (v.rootMap (hop e))),
              ∀ z, v'.rootMap rfl z = y → z ∈ Submodule.span B.chain.algebra (Set.range (m e)) := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem y hy =>
              obtain ⟨x, rfl⟩ := hy
              exact fun z hz => Submodule.subset_span ⟨x, hj.1 ((hm e x).trans hz.symm)⟩
            | zero =>
              exact fun z hz => by
                rw [hj.1 (hz.trans (map_zero _).symm)]
                exact zero_mem _
            | add a a' _ _ ha ha' =>
              intro z hz
              obtain ⟨za, rfl⟩ := hj.2 a
              obtain ⟨za', rfl⟩ := hj.2 a'
              rw [hj.1 (hz.trans (map_add _ za za').symm)]
              exact add_mem (ha za rfl) (ha' za' rfl)
            | smul s a _ ha =>
              intro z hz
              obtain ⟨za, rfl⟩ := hj.2 a
              obtain ⟨s', rfl⟩ := hv'.2 s
              rw [hj.1 (hz.trans (map_smulₛₗ _ s' za).symm)]
              exact Submodule.smul_mem _ _ (ha za rfl)
          exact key _ ((v.span_range_rootMap (hop e)).ge Submodule.mem_top) z rfl
        · have hle : (d.lift v'.chain.operation).1 ≤ d.1.lift v'.chain.operation := le_rfl
          refine (bijective_of_span_range hv' _
            (RootedGlobalChain.span_range_lineMap v'.chain hle)).1 ?_
          rw [lineMap_comp h v'.chain hv _ hle (congrArg Subtype.val (hop e)).le,
            v'.square_rootMap rfl hle, hm e, hm e, ← v.square_rootMap (hop e)]
        · obtain rfl := hcov.lift_injective e₁
          exact hm e x
      · have hlt : ((vc' b).chain.cutBefore D₀).1.inputs.ncard < n :=
          hc ▸ Set.ncard_lt_ncard (hcov.lt hD₀)
        obtain ⟨hsp, hsq⟩ := (hr _ hlt).1 (cutBefore_precomp (vc' b).chain h D₀)
        obtain ⟨ra, hra, hrasp, hrasq⟩ := exists_rootStep hχ (hvc' b) (ht b D₀) (htsq b D₀) hsp
          (hb := (congrArg Subtype.val (cutBefore_precomp (vc' b).chain h D₀)).le) hsq
          (congrArg Subtype.val (cutAfter_precomp (vc' b).chain h D₀)).le
        refine ⟨fun {D} e => ra.comp (A.rootCast
          (e.trans (cutAfter_precomp (vc' b).chain h D₀).symm)), fun {D} e => ?_,
          fun {D d} e e₁ => absurd e₁ (hcov.ne_lift hD₀ d), fun b' D hD e => ?_⟩
        · obtain rfl : D = ((vc' b).chain.precomp h).cutAfter D₀ :=
            e.trans (cutAfter_precomp (vc' b).chain h D₀).symm
          exact ⟨hrasp, hrasq⟩
        · obtain ⟨rfl, he⟩ := Sigma.mk.inj (hcov.eq_of_eq hD hD₀ e)
          obtain rfl := eq_of_heq he
          exact hra
    choose m hm₁ hm₂ hm₃ using ext
    let r' : RootFamily A B h := fun {_ c} e =>
      if hc : c.1.inputs.ncard = n then m c hc e else r e
    refine ⟨r', fun c hc => ?_⟩
    have step : ∀ b D, D.before.inputs = ∅ → (vc' b).chain.cutAfter D = c →
        r' (cutBefore_precomp (vc' b).chain h D) = r (cutBefore_precomp (vc' b).chain h D) :=
      fun b D hD e => dif_neg (ne_of_lt (lt_of_lt_of_le (Set.ncard_lt_ncard (hcov.lt hD))
        (e ▸ Nat.lt_succ_iff.1 hc)))
    rcases (Nat.lt_succ_iff.1 hc).eq_or_lt with hn | hn
    · refine ⟨fun {D} e => ?_, fun {D d} e e₁ e₂ x => ?_, fun b D hD e => ?_⟩
      · simp only [r', dif_pos hn]
        exact hm₁ c hn e
      · simp only [r', dif_pos hn]
        exact hm₂ c hn e e₁ e₂ x
      · change IsStep _ _ _ _ (r' (cutBefore_precomp (vc' b).chain h D))
          (r' (cutAfter_precomp (vc' b).chain h D))
        rw [step b D hD e]
        subst e
        simp only [r', dif_pos hn]
        exact hm₃ _ hn b D hD rfl
    · refine ⟨fun {D} e => ?_, fun {D d} e e₁ e₂ x => ?_, fun b D hD e => ?_⟩
      · simp only [r', dif_neg hn.ne]
        exact (hr c hn).1 e
      · simp only [r', dif_neg hn.ne]
        exact (hr c hn).2.1 e e₁ e₂ x
      · change IsStep _ _ _ _ (r' (cutBefore_precomp (vc' b).chain h D))
          (r' (cutAfter_precomp (vc' b).chain h D))
        rw [step b D hD e]
        subst e
        simp only [r', dif_neg hn.ne]
        exact (hr _ hn).2.2 b D hD rfl

/-- **A morphism of chains into a covered chain lifts to the roots when its composites to the
parts do.** -/
theorem exists_rootedHom_of_parts (hχ : IsDetRatio χ)
    (hcov : IsCutCover v'.chain fun b => (vc' b).chain)
    (hv' : Function.Bijective v'.chain.map.hom.toRingHom)
    (hvc' : ∀ b, Function.Bijective (vc' b).chain.map.hom.toRingHom)
    (h : GlobalChain.Hom A.chain B.chain) (v : A ⟶ Q)
    (hv : GlobalChain.Hom.comp h v'.chain = v.chain) (vc : ∀ b, RootedCrossChain χ A (B₀ b))
    (hvc : ∀ b, (vc' b).chain.precomp h = (vc b).chain) :
    ∃ g : A ⟶ B, g.chain = h ∧ g ≫ v' = v ∧ ∀ b, (vc' b).precomp g hχ = vc b := by
  have : ∀ b, ∃ (t : ∀ D, ((vc' b).chain.precomp h).RootRatio D →ₛₗ[
      ((vc' b).chain.precomp h).map.hom.toRingHom] (B₀ b).rootModule D)
      (h₁ : ∀ D, Submodule.span (B₀ b).colourChain.chain.algebra (Set.range (t D)) = ⊤)
      (h₂ : ∀ D, ((vc' b).chain.precomp h).RootSquaresTo (t D) ((B₀ b).square D)
        (χ ((vc' b).chain.precomp h) D))
      (h₃ : ∀ {D₁ D₂ D₃} (hs : RootSet.IsSplit D₁ D₂ D₃) u₁ u₂,
        t D₃ (((vc' b).chain.precomp h).composeRatio hs u₁ u₂) =
          (B₀ b).point.mul hs (t D₁ u₁ ⊗ₜ t D₂ u₂)),
      vc b = ⟨(vc' b).chain.precomp h, t, h₁, h₂, h₃, hχ⟩ := by
    intro b
    have key : ∀ (f : RootedCrossChain χ A (B₀ b)) (c : CrossChain A.chain (B₀ b).colourChain),
        c = f.chain → ∃ t h₁ h₂ h₃, f = ⟨c, t, h₁, h₂, h₃, hχ⟩ := by
      rintro ⟨_, t, h₁, h₂, h₃⟩ c rfl
      exact ⟨t, h₁, h₂, h₃, rfl⟩
    exact key (vc b) _ (hvc b)
  choose t ht htsq htm hvc using this
  obtain ⟨r, hr, hq, hs⟩ := exists_rootFamily hχ hcov hv' hvc' h v hv t ht htsq htm
  let g : A ⟶ B := homOfRootFamily h r hr
  refine ⟨g, rfl, RootedGlobalChain.Hom.ext' hv fun {D c} e e' => AddMonoidHom.ext fun x => ?_,
    fun b => ?_⟩
  · have e₁ : D = (c.lift v'.chain.operation).lift h.operation :=
      e.trans (Subtype.ext (c.1.lift_comp h.operation v'.chain.operation))
    exact (RootedGlobalChain.rootMap_comp g v' e e₁ rfl x).trans (hq e₁ rfl e' x)
  · rw [hvc b]
    refine RootedCrossChain.ext' rfl fun D u u' hu => ?_
    rw [show u' = u from LinearMap.ext fun x => hu rfl rfl x]
    exact hs b D u _ fun x => (vc' b).chain.transferRatio_apply g D u x

end LanglandsSpectral

end

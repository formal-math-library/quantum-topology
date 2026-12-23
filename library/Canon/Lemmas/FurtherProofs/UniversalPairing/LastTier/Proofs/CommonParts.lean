/-
Two unions with a common part have a common subgroup over it.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.MarksAgree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SolidExchange

/-!
# Unions that can be compared

Two three-manifolds have the same incompressible boundary, and the path classes in the pieces that
meet it correspond.  Then any two unions with a common part have a common subgroup that contains the
group of this part, and the marks from the common part agree over it.  So the unions can be compared
in the sense of `UniversalPairing.UnionMarks.HasCommonParts`.

## Main results

* `UniversalPairing.isCommonPart_unionMarks`: marks from a common part agree.
* `UniversalPairing.hasCommonParts_unionMarks`: the unions can be compared.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open NormalSurfaces.TorusUniqueness (TopBandFamily)

noncomputable section

namespace UniversalPairing

/-- A mark at a subgroup is visible in every larger one. -/
theorem Mark.IsAt.isVisibleIn {Γ : Type} [Group Γ] {w : Mark Γ} {T L : Subgroup Γ} (hw : w.IsAt T)
    (h : T ≤ L) : w.IsVisibleIn L := by
  cases w with
  | fibre c hc => exact .inl (hw.imp fun _ => And.imp_left (h ·))
  | rigid K hK => exact hw.elim
  | torus T' hT =>
    obtain rfl := hw
    rw [Mark.IsVisibleIn, inf_eq_left.2 h]
    rintro rfl
    exact hT.not_isCyclic inferInstance

/-- **Vertex maps** pass to isomorphic groups. -/
theorem IsVertexMap.exists_comp {G G' H V : Type} [Group G] [Group G'] [Group H] [MulAction G V]
    {T : SimpleGraph V} {v : V} {f : H →* G} (h : IsVertexMap T v f) (e : G ≃* G') :
    ∃ (V : Type) (_ : MulAction G' V) (T : SimpleGraph V) (v : V),
      IsVertexMap T v (e.toMonoidHom.comp f) := by
  let act := MulAction.compHom V e.symm.toMonoidHom
  have hs (g : G) (u : V) (hg : g • u = u) : e g • u = u := by
    change e.symm (e g) • u = u
    rwa [e.symm_apply_apply]
  refine ⟨V, act, T, v, h.toIsCommutativeTree.comp e.symm.toMonoidHom e.symm.injective,
    fun u w huw _ => h.not_isCyclic huw (isCyclic_of_injective
      ((e.toMonoidHom.comp (stabilizer G u ⊓ stabilizer G w).subtype).codRestrict
        (stabilizer G' u ⊓ stabilizer G' w) fun g => ⟨hs g u g.2.1, hs g w g.2.2⟩)
      fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))),
    e.injective.comp h.injective, ?_⟩
  ext g
  obtain ⟨g, rfl⟩ := e.surjective g
  have h1 : g ∈ f.range ↔ g • v = v := by rw [h.range_eq, mem_stabilizer_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact hs g v (h1.1 ⟨x, e.injective hx⟩)
  · intro hg
    have hg' : e.symm (e g) • v = v := hg
    rw [e.symm_apply_apply] at hg'
    obtain ⟨x, rfl⟩ := h1.2 hg'
    exact ⟨x, rfl⟩

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))}
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}

section Agree

variable {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {hglue}

/-- **Marks from a common part agree** over every common subgroup over this part. -/
theorem isCommonPart_unionMarks {x : Bool} {X X' : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)} {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i)
    (hi' : IsPart A x i') (hX : IsToral X) (hX' : IsToral X') {H : Type} [Group H]
    {k : FundamentalGroup (A x).carrier (a x) →* H} {f : H →* FundamentalGroup X.carrier (i (a x))}
    {f' : H →* FundamentalGroup X'.carrier (i' (a x))}
    (hk : f.comp k = FundamentalGroup.map i (a x))
    (hk' : f'.comp k = FundamentalGroup.map i' (a x))
    (hf : ∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i (a x))) V)
      (T : SimpleGraph V) (v : V), IsVertexMap T v f)
    (hf' : ∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (i' (a x))) V)
      (T : SimpleGraph V) (v : V), IsVertexMap T v f') :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) hglue).IsCommonPart hi hi' f f' where
  exists_isVertexMap := hf
  exists_isVertexMap' := hf'
  exists_comp_eq := ⟨k, hk, hk'⟩
  agree w := by
    have key : ∀ {X X' : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
        {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) (hi' : IsPart A x i')
        (_ : IsToral X') {f : H →* FundamentalGroup X.carrier (i (a x))}
        {f' : H →* FundamentalGroup X'.carrier (i' (a x))},
        f.comp k = FundamentalGroup.map i (a x) → f'.comp k = FundamentalGroup.map i' (a x) →
        (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i (a x))) V)
          (T : SimpleGraph V) (v : V), IsVertexMap T v f) →
        (∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (i' (a x))) V)
          (T : SimpleGraph V) (v : V), IsVertexMap T v f') → ∀ w : sideMarks a x,
        (sideMark hA hi w).HasSolidSide f → (sideMark hA hi w).Agree f f' (sideMark hA hi' w) := by
      rintro X X' i i' hi hi' hX f f' hk hk' ⟨V, _, T, v, hf⟩ ⟨V', _, T', v', hf'⟩ w hw
      obtain ⟨U, _, R, hR, hV, hKK⟩ := hX.exists_isTorusTree (i' (a x))
      have h1 := footprint_sideMark hA hi w
      have h2 := footprint_sideMark hA hi' w
      rw [← hk] at h1
      rw [← hk'] at h2
      exact Mark.agree_of_footprint_eq hf hf' hR hV hKK (fun c d => hX.eq_of_isLarge _)
        (Injective.of_comp (f := f) (by rw [← MonoidHom.coe_comp, hk]; exact hA.injective_map hi _))
        (h1 ▸ w.2.1) (h2.trans h1.symm) hw
    rintro (hw | hw)
    · exact key hi hi' hX' hk hk' hf hf' w hw
    · exact (key hi' hi hX hk' hk hf' hf w hw).symm

end Agree

/-- Every part of a union is the second part of a union, up to an isomorphism of the groups. -/
theorem IsPart.exists_mulEquiv {x : Bool} {X : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) (hX : ConnectedSpace X.carrier)
    (p : (A x).carrier) : ∃ (y : Bool) (Y : ClosedOrientedManifold 3) (_ : ConnectedSpace Y.carrier)
      (a : _) (b : _) (j : _) (l : _) (h : (A y).IsUnionAlong (A x) a b Y j l)
      (e : FundamentalGroup Y.carrier (unionRight h p) ≃* FundamentalGroup X.carrier (i p)),
      e.toMonoidHom.comp (FundamentalGroup.map (unionRight h) p) = FundamentalGroup.map i p := by
  obtain ⟨y, Y, a, b, j, l, h, e, he⟩ := hi.exists_right
  refine ⟨y, Y, e.surjective.connectedSpace e.continuous, a, b, j, l, h, ?_⟩
  rw [← he]
  refine ⟨(homeomorphEquiv e (i p)).symm, MonoidHom.ext fun l => ?_⟩
  change (homeomorphEquiv e (i p)).symm _ = _
  rw [MulEquiv.symm_apply_eq]
  induction l using Quotient.inductionOn with
  | _ γ => rfl

section Parts

variable {F : ∀ x, TopBandFamily (A x).carrier}
  (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
  [∀ x, ConnectedSpace (A x).carrier]
include φ

/-- **A common subgroup** of two unions with a common part, over the group of this part. -/
theorem IsPart.exists_isVertexMap
    (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)) {x : Bool}
    {X X' : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
    {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) (hi' : IsPart A x i')
    (hX : ConnectedSpace X.carrier) (hX' : ConnectedSpace X'.carrier) (p : (A x).carrier) :
    ∃ (H : Type) (_ : Group H) (k : FundamentalGroup (A x).carrier p →* H)
      (f : H →* FundamentalGroup X.carrier (i p)) (f' : H →* FundamentalGroup X'.carrier (i' p)),
      f.comp k = FundamentalGroup.map i p ∧ f'.comp k = FundamentalGroup.map i' p ∧
        (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i p)) V) (T : SimpleGraph V)
          (v : V), IsVertexMap T v f) ∧
        ∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (i' p)) V) (T : SimpleGraph V)
          (v : V), IsVertexMap T v f' := by
  obtain ⟨y, Y, _, a, b, j, l, h, e, he⟩ := hi.exists_mulEquiv hX p
  obtain ⟨y', Y', _, a', b', j', l', h', e', he'⟩ := hi'.exists_mulEquiv hX' p
  obtain ⟨H, _, k, f, f', hk, hk', ⟨_, _, _, _, hf⟩, ⟨_, _, _, _, hf'⟩, -⟩ := exists_commonPart h h'
    (injective_map_union h (hinj y) (hinj x)).1 (injective_map_union h' (hinj y') (hinj x)).1
    (φ.between y y') p
  exact ⟨H, _, k, e.toMonoidHom.comp f, e'.toMonoidHom.comp f',
    by rw [MonoidHom.comp_assoc, hk, he], by rw [MonoidHom.comp_assoc, hk', he'],
    hf.exists_comp e, hf'.exists_comp e'⟩

end Parts

variable {F : ∀ x, TopBandFamily (A x).carrier}
  (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
  [∀ x, ConnectedSpace (A x).carrier] {hglue}

/-- **The unions of two manifolds can be compared.** -/
theorem hasCommonParts_unionMarks
    (htoral : ∀ {x : Bool} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1) :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := fun r => r.2.1)
      (t := fun r => r.1) (outer := outerLoop φ g) hglue).HasCommonParts where
  injective_mark hi w w' e := Subtype.ext ((footprint_sideMark hA hi w).symm.trans
    ((congrArg _ e).trans (footprint_sideMark hA hi w')))
  mem_range_mark {x X i} hi w T hw hT := by
    have h1 : (w.footprint (FundamentalGroup.map i (a x))).IsVisible :=
      (Mark.isVisible_footprint_iff (hA.injective_map hi _)).2 (hw.isVisibleIn hT)
    exact ⟨⟨_, h1, X, i, hi, w, rfl⟩, (eq_sideMark hA hi rfl).symm⟩
  injective_map h := hA.injective_map (isPart_left h) _
  pathConnectedSpace {_ _ _ _ X _ _} h := by
    have := (htoral (isPart_left h)).connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  nonempty_liveTree h := by
    have := (htoral (isPart_left h)).connectedSpace
    exact ⟨liveTree h hglue (hT h) (htf h)⟩
  exists_left {x _ _ _ _ _ _ _ _ _ _ _ _} h h' := by
    have hX := htoral (isPart_left h)
    have hX' := htoral (isPart_left h')
    obtain ⟨H, _, k, f, f', hk, hk', hf, hf'⟩ := (isPart_left h).exists_isVertexMap φ hinj
      (isPart_left h') hX.connectedSpace hX'.connectedSpace (a x)
    exact ⟨H, _, f, f', isCommonPart_unionMarks _ _ hX hX' hk hk' hf hf'⟩
  exists_right {_ _ x x' y _ _ _ _ _ _ _ _ _ _} h h' ρ ρ' hρ harc := by
    have hX := htoral (isPart_right h)
    have hX' := htoral (isPart_right h')
    have := hX.connectedSpace
    have := hX'.connectedSpace
    obtain ⟨H, _, k, f, f', hk, hk', hf, hf', hol⟩ := exists_commonPart h h'
      (injective_map_union h (hinj x) (hinj y)).1 (injective_map_union h' (hinj x') (hinj y)).1
      (φ.between x x') (a y)
    exact ⟨H, _, f, f', isCommonPart_unionMarks _ _ hX hX' hk hk' hf hf',
      hol ρ ρ' hρ (sameMark_of_isUnionAlong φ g h h' hρ harc)⟩

end UniversalPairing

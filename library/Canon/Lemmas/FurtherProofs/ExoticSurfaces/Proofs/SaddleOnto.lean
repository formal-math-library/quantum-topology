/-
A saddle to two knots beside each other, followed by a cobordism of the one to the empty link.
-/
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.FarChains
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.LoopChains
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RationallyOnto
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.UnionDots
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.UnitChains

/-!
# Saddles to two knots beside each other

A saddle leads from a knot to two knots beside each other, and a cobordism from the first of them to
the empty link.  If this cobordism kills a cycle, but not its dots, then the two together are
rationally onto.

## Main result

* `FurtherProofs.ExoticSurfaces.exists_isRationallyOnto`.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna
open scoped Manifold
open Canon.LinkHomology
open TopologicalFour.BallSurfaces

namespace FurtherProofs.ExoticSurfaces

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {A B X Y Z : DrawnRecord} {V : OrientedTangleDiagram []}

/-- The dot at a point of a cycle is a cycle. -/
theorem d_eq_zero_of_pointDot {p : MarkedPoint X.frame.drawnDiagram.diagram.toUnorientedDiagram}
    {r : ℤ} {a a' : (X.diagram.chainsOver ℤ (so X.diagram)).X r}
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0)
    (h : recordChains so X r a' =
      pointDot ℤ X.frame.drawnDiagram.diagram p (recordChains so X r a)) :
    (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a' = 0 := by
  refine recordChains_injective (r + 1) ?_
  rw [map_zero, ← khovanovDifferential_recordChains, h]
  refine (LinearMap.congr_fun (khovanovDifferential_comp_pointDot ℤ X.frame.drawnDiagram.diagram
    (isPlanar_diagram _) p) _).trans ?_
  exact (congrArg (pointDot ℤ X.frame.drawnDiagram.diagram p)
    (khovanovDifferential_recordChains_eq_zero ha)).trans (map_zero _)

/-- There is a dot at each point of a chain. -/
theorem exists_recordChains_eq_pointDot
    (p : MarkedPoint X.frame.drawnDiagram.diagram.toUnorientedDiagram) {r : ℤ}
    (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r) : ∃ a', recordChains so X r a' =
      pointDot ℤ X.frame.drawnDiagram.diagram p (recordChains so X r a) := by
  refine exists_recordChains_eq fun g hg => ?_
  refine (pointDot_apply ℤ _ p _ g.state g.label).trans ?_
  split_ifs
  · exact recordChains_mem r a _ (by exact hg)
  · rfl

/-- The sign of the colour at a marked point. -/
def pointSign (X : Canon.DrawnDiagram) (p : MarkedPoint X.diagram.toUnorientedDiagram) : ℤˣ :=
  if windingColour X p then -1 else 1

theorem signedDot_apply (X : Canon.DrawnDiagram) (p : MarkedPoint X.diagram.toUnorientedDiagram)
    (v : Chains ℤ X.diagram) :
    signedDot ℤ X p v = (pointSign X p : ℤ) • pointDot ℤ X.diagram p v := by
  rw [signedDot, pointSign, LinearMap.smul_apply]
  split_ifs <;> rfl

/-- **A saddle between two knots beside each other and a knot**, followed by its reverse, acts on
the product of two cycles by the dots on the factors. -/
theorem exists_isValueAt_pairing (u : A.diagram.Union Y.diagram V) (h : A.IsLeftOf Y)
    (hA : A.frame.n = 1) (hY : Y.frame.n = 1) (hX : X.frame.n = 1)
    {S : Knot.LinkCobordism (A.beside Y u h).link X.link} (hS : S.HasPosHessian)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1) {p q n : ℤ} (hn : p + q = n)
    {a : (A.diagram.chainsOver ℤ (so A.diagram)).X p}
    {b : (Y.diagram.chainsOver ℤ (so Y.diagram)).X q}
    (ha : (A.diagram.chainsOver ℤ (so A.diagram)).d p (p + 1) a = 0)
    (hb : (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) b = 0) :
    ∃ (c : ℤ) (ε ε' : ℤˣ) (x : _) (a' : (A.diagram.chainsOver ℤ (so A.diagram)).X p)
      (b' : (Y.diagram.chainsOver ℤ (so Y.diagram)).X q), c ≠ 0 ∧
      (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) b' = 0 ∧
      recordChains so A p a' = pointDot ℤ A.frame.drawnDiagram.diagram x (recordChains so A p a) ∧
      IsValueAt so (X := A.beside Y u h) (X' := A.beside Y u h) (S.stack S.reverse) (r := n)
        (u.pairing ℤ (so _) (so _) (so _) p q n hn a b)
        (c • ((ε : ℤ) • u.pairing ℤ (so _) (so _) (so _) p q n hn a' b +
          (ε' : ℤ) • u.pairing ℤ (so _) (so _) (so _) p q n hn a b')) := by
  have : Subsingleton (Fin A.frame.n) := by rw [hA]; infer_instance
  have : Subsingleton (Fin Y.frame.n) := by rw [hY]; infer_instance
  set Z := A.beside Y u h
  set i : Fin A.frame.n := ⟨0, by omega⟩
  set j : Fin Y.frame.n := ⟨0, by omega⟩
  set x := componentPoint A.frame.drawnDiagram i
  set y := componentPoint Y.frame.drawnDiagram j
  obtain ⟨c, hc, hloop⟩ := exists_isValueAt_stack_reverse (so := so) (X := Z)
    (show A.frame.n + Y.frame.n ≠ 0 by omega) hX hS hχ
  obtain ⟨a', hda⟩ := exists_recordChains_eq_pointDot x a
  obtain ⟨b', hdb⟩ := exists_recordChains_eq_pointDot y b
  refine ⟨c, pointSign Z.frame.drawnDiagram (leftPoint u x),
    pointSign Z.frame.drawnDiagram (rightPoint u y), x, a', b', hc, d_eq_zero_of_pointDot hb hdb,
    hda, hloop (d_pairing_eq_zero u hn ha hb) ⟨1, ?_⟩⟩
  set D := Z.frame.drawnDiagram
  set w := recordChains so Z n (u.pairing ℤ (so _) (so _) (so _) p q n hn a b)
  have hw : khovanovDifferential ℤ D.diagram w = 0 :=
    khovanovDifferential_recordChains_eq_zero (X := Z) (d_pairing_eq_zero u hn ha hb)
  have hsum : ∑ k, signedDot ℤ D (componentPoint D k) w =
      signedDot ℤ D (componentPoint D (Fin.castAdd Y.frame.n i)) w +
        signedDot ℤ D (componentPoint D (Fin.natAdd A.frame.n j)) w :=
    (Fin.sum_univ_add (a := A.frame.n) (b := Y.frame.n) fun k =>
      signedDot ℤ D (componentPoint D k) w).trans
        (congrArg₂ (· + ·) (Fintype.sum_subsingleton _ i) (Fintype.sum_subsingleton _ j))
  have h₁ := eqOnHomology_signedDot ℤ D (p := leftPoint u x)
    (q := componentPoint D (Fin.castAdd Y.frame.n i)) ((pointComponent_leftPoint u h x).trans
      ((congrArg (Fin.castAdd Y.frame.n)
        (pointComponent_componentPoint A.frame.drawnDiagram i)).trans
        (pointComponent_componentPoint D _).symm)) w hw
  have h₂ := eqOnHomology_signedDot ℤ D (p := rightPoint u y)
    (q := componentPoint D (Fin.natAdd A.frame.n j)) ((pointComponent_rightPoint u h y).trans
      ((congrArg (Fin.natAdd A.frame.n)
        (pointComponent_componentPoint Y.frame.drawnDiagram j)).trans
        (pointComponent_componentPoint D _).symm)) w hw
  have hlin : ∀ v v' : (Z.diagram.chainsOver ℤ (so Z.diagram)).X n, ∀ e e' : ℤ,
      recordChains so Z n (c • (e • v + e' • v')) =
        c • (e • recordChains so Z n v + e' • recordChains so Z n v') := fun v v' e e' => by
    rw [map_zsmul, map_add, map_zsmul, map_zsmul]
  have hL := (hlin _ _ _ _).trans (congrArg (c • ·) (congrArg₂ (· + ·)
    ((congrArg _ (recordChains_pairing_leftPoint (Z := Z) hda b)).trans
      (signedDot_apply D (leftPoint u x) w).symm)
    ((congrArg _ (recordChains_pairing_rightPoint (Z := Z) a hdb)).trans
      (signedDot_apply D (rightPoint u y) w).symm)))
  refine (congrArg (fun v => v - ((1 : ℤˣ) : ℤ) • c • ∑ k, signedDot ℤ D (componentPoint D k) w ∈
    LinearMap.range (khovanovDifferential ℤ D.diagram)) hL).mpr ?_
  rw [hsum, Units.val_one, one_smul, ← smul_sub, add_sub_add_comm]
  exact Submodule.smul_mem _ c (add_mem h₁ h₂)

variable (so) in
/-- **A cobordism tells a cycle from its dots** if it kills the cycle, but no dot on it. -/
structure TellsFromDots (C : Knot.LinkCobordism A.link B.link)
    (a : (A.diagram.chainsOver ℤ (so A.diagram)).X 0) : Prop where
  /-- It is a cycle. -/
  d_eq_zero : (A.diagram.chainsOver ℤ (so A.diagram)).d 0 (0 + 1) a = 0
  /-- The cobordism kills it. -/
  isValueAt : IsValueAt so C a (0 : (B.diagram.chainsOver ℤ (so B.diagram)).X 0)
  /-- It kills no dot on the cycle. -/
  ne_zero : ∀ {p a' c}, recordChains so A 0 a' =
    pointDot ℤ A.frame.drawnDiagram.diagram p (recordChains so A 0 a) → IsValueAt so C a' c → c ≠ 0

/-- **A saddle to two knots beside each other, then a cobordism of the first to the empty link**, is
rationally onto if the cobordism tells a cycle from its dots. -/
theorem exists_isRationallyOnto (hA : A.frame.n = 1) (hB : B.frame.n = 0)
    {C : Knot.LinkCobordism A.link B.link} (hC : ∀ so, ∃ a, TellsFromDots so C a) :
    ∃ b, ∀ Y : DrawnRecord, Y.IsFarRight b → Y.frame.n = 1 →
      ∃ (V' : OrientedTangleDiagram []) (u' : B.diagram.Union Y.diagram V') (h' : B.IsLeftOf Y)
        (hav : C.AvoidsLink Y.link) (I : Knot.LinkCobordism (B.beside Y u' h').link Y.link),
        I.IsTrack ∧ ∀ {V : OrientedTangleDiagram []} (u : A.diagram.Union Y.diagram V)
          (h : A.IsLeftOf Y) {X Z : DrawnRecord} (_ : X.frame.n = 1)
          {S : Knot.LinkCobordism X.link (A.beside Y u h).link} (_ : S.reverse.HasPosHessian)
          (_ : AlgebraicTopology.eulerCharacteristic S.reverse.surface = -1)
          {R : Knot.LinkCobordism Y.link Z.link} (_ : R.IsTrack) (so), IsRationallyOnto so
            (S.stack (Knot.LinkCobordism.stack (L₁ := (B.beside Y u' h').link)
              (C.beside Y.link hav) (I.stack R))) := by
  obtain ⟨b₀, hfar⟩ := carriesFar A B C
  obtain ⟨b₁, hleft⟩ := B.exists_isFarRight_isLeftOf
  obtain ⟨b₂, havoid⟩ := DrawnRecord.exists_isFarRight_avoidsLink C
  refine ⟨max b₀ (max b₁ b₂), fun Y hY hYn => ?_⟩
  have hY₀ : Y.IsFarRight b₀ := hY.mono (by simp)
  have h' := hleft Y (hY.mono (by simp))
  have hav := havoid Y (hY.mono (by simp))
  set u' := OrientedTangleDiagram.unionEmpty Y.diagram (DrawnRecord.numCrossings_eq_zero hB)
    (DrawnRecord.loops_eq_zero hB) (DrawnRecord.regions_eq_one hB)
  obtain ⟨I, -, hI⟩ := DrawnRecord.exists_isPlanarIsotopy_unionEmpty hB h'
  have hIt : I.IsTrack := by
    obtain ⟨Φ, e, hΦ, -⟩ := id hI
    exact isTrack_of_trace hΦ
  refine ⟨Y.diagram, u', h', hav, I.reverse, hIt.reverse,
    fun {V} u h X Z hX S hS hχ R hR so r v hv => ?_⟩
  obtain ⟨a, ha⟩ := hC so
  obtain ⟨y, hy, hRy⟩ := exists_isValueAt (so := so) R.reverse hv
  replace hRy := hRy.reverse hR.reverse hv
  rw [Knot.LinkCobordism.reverse_reverse] at hRy
  have hw := d_pairing_eq_zero u (zero_add r) ha.d_eq_zero hy
  obtain ⟨c, ε, ε', x, a', y', hc, hy', hx, hloop⟩ :=
    exists_isValueAt_pairing u h hA hYn hX hS hχ (zero_add r) ha.d_eq_zero hy
  have ha' := d_eq_zero_of_pointDot ha.d_eq_zero hx
  rw [Knot.LinkCobordism.reverse_reverse] at hloop
  obtain ⟨x₀, hx₀, hSx⟩ := exists_isValueAt (so := so) (X := A.beside Y u h) (X' := X) S.reverse hw
  obtain ⟨w, -, hSw⟩ := exists_isValueAt (so := so) (X := X) (X' := A.beside Y u h) S hx₀
  have hS' := hSw.congr (hloop.unique (hSx.stack hSw) hw)
  obtain ⟨c₀, -, hCa'⟩ := exists_isValueAt (so := so) C ha'
  obtain ⟨m, hm, hunit⟩ := exists_pairing_unionEmpty_eq (Y := Y.diagram)
    (DrawnRecord.numCrossings_eq_zero hB) (DrawnRecord.loops_eq_zero hB)
    (DrawnRecord.regions_eq_one hB) c₀
  have h₁ := hfar Y hY₀ so u u' h h' hav (zero_add r) ha' hy hCa'
  have h₂ := hfar Y hY₀ so u u' h h' hav (zero_add r) ha.d_eq_zero hy' ha.isValueAt
  rw [show u'.pairing ℤ (so _) (so _) (so _) 0 r r (zero_add r) c₀ y = m • y from hunit r _ y] at h₁
  rw [map_zero, LinearMap.zero_apply] at h₂
  have h₃ := ((h₁.zsmul (ε : ℤ)).add_zsmul h₂
    (d_pairing_eq_zero u (zero_add r) ha.d_eq_zero hy') ε').zsmul c
  have h₄ := (isValueAt_planar (so := so) Y.shows' (B.beside Y u' h').shows' hI
    (c • (ε : ℤ) • m • y)).reverse hIt (by
      rw [map_zsmul, map_zsmul, map_zsmul, hy, zsmul_zero, zsmul_zero, zsmul_zero])
  refine ⟨c * ε * m, x₀, mul_ne_zero (mul_ne_zero hc ε.ne_zero) fun h0 =>
    ha.ne_zero hx hCa' (hm h0), hx₀, hS'.stack (h₃.stack (h₄.stack ?_))⟩
  have h₅ := hRy.zsmul (c * ε * m)
  rwa [mul_zsmul, mul_zsmul] at h₅

end FurtherProofs.ExoticSurfaces

end

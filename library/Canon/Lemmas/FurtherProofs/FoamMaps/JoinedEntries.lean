/-
Pairs of instantons on the parts of a composite as pairs of solutions over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.FoamMaps.SplitIso
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticIso
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrbitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ReindexedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions
import Canon.Lemmas.FurtherProofs.Webs.CountedEntries
import Canon.Lemmas.FurtherProofs.Webs.InstantonLimits
import Canon.Lemmas.FurtherProofs.Webs.InstantonReadings
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion
import Canon.Lemmas.FurtherProofs.Webs.StaticInstantons

/-!
# Pairs of instantons on the parts of a composite

Pairs of instantons of index zero on two cobordisms which have the same limit on the neck may make
up a given marked bundle over the composite.  They are counted by pairs of solutions over the
orbifolds of the two parts with the same limit on the neck, modulo automorphisms.

## Main definition

* `FurtherProofs.FoamMaps.Composite.Pair`: such pairs of instantons.

## Main results

* `FurtherProofs.FoamMaps.Composite.exists_pair`: pairs of solutions are pairs of instantons.
* `FurtherProofs.FoamMaps.Composite.hasEntries_chainMapOn`: their numbers.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open GaugeAnalysis GaugeAnalysis.BifoldConnection
open GaugeAnalysis.MarkedExamples (equivalence_isIso)

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

/-- A form which an isomorphism carries to a given one is determined by the isomorphism. -/
private theorem eq_of_carries {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
    {σ τ : FrameZeroForm A} {B C D : FrameOneForm A} (hσ : P.IsBundleIso Q σ)
    (h : ∀ i, ∀ x ∈ A.domain i, σ i x = τ i x) (hB : P.IsConnection B) (hC : P.IsConnection C)
    (h₁ : Carries σ B D) (h₂ : Carries τ C D) : B = C := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · funext μ
    have h3 : σ i =ᶠ[nhds x] τ i :=
      Filter.eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (h i)
    have h4 : pderiv μ (σ i) x = pderiv μ (τ i) x := by rw [pderiv, h3.fderiv_eq, pderiv]
    have h5 := h₁ i x hx μ
    have h6 := (hσ.2.1 i x hx).1
    rw [h i x hx] at h5 h6
    rw [h4, h₂ i x hx μ, sub_left_inj] at h5
    rw [← one_mul (B i x μ), ← h6, mul_assoc, ← h5, ← mul_assoc, h6, one_mul]
  · rw [hB.2.1 i x hx, hC.2.1 i x hx]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w}
  {b : FloerData (𝓡 3) S' U' w'} {d : FloerData (𝓡 3) S'' U'' w''}
  {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {γ : MarkedConnection d.atlas U'' w''} {c₁ : MarkedConnection X.atlas U₁ w₁}
  {c₂ : MarkedConnection Y.atlas U₂ w₂} {c : MarkedConnection Z.atlas U₃ w₃} {h : Composite X Y Z}

variable (X Y α β γ c₁ c₂) in
/-- Instantons of index zero on given bundles over the two parts, with one limit on the neck. -/
structure Pair where
  /-- The first instanton. -/
  left : {B // c₁.bundle.IsConnection B}
  /-- Its limit on the first end. -/
  start : {A // α.bundle.IsConnection A}
  /-- The limit of both instantons on the neck. -/
  middle : {A // β.bundle.IsConnection A}
  /-- The second instanton. -/
  right : {B // c₂.bundle.IsConnection B}
  /-- Its limit on the last end. -/
  stop : {A // γ.bundle.IsConnection A}
  isInstanton_left : X.IsInstanton (c₁.withForm left, α.withForm start, β.withForm middle)
  hasIndex_left : X.HasIndex (c₁.withForm left, α.withForm start, β.withForm middle) 0
  isInstanton_right : Y.IsInstanton (c₂.withForm right, β.withForm middle, γ.withForm stop)
  hasIndex_right : Y.HasIndex (c₂.withForm right, β.withForm middle, γ.withForm stop) 0

namespace Pair

/-- The class of the first limit. -/
def source (t : Pair X Y α β γ c₁ c₂) : a.CriticalClass :=
  Quot.mk _ ⟨α.withForm t.start, t.isInstanton_left.1⟩

/-- The class of the last limit. -/
def target (t : Pair X Y α β γ c₁ c₂) : d.CriticalClass :=
  Quot.mk _ ⟨γ.withForm t.stop, t.isInstanton_right.2.1⟩

variable [CompactSpace M] {x : a.CriticalClass} {y y' : b.CriticalClass} {z : d.CriticalClass}

omit [CompactSpace M] in
/-- The classes of the two instantons. -/
def classes (t : Pair X Y α β γ c₁ c₂) (hx : t.source = x) (hz : t.target = z) :
    Σ y, X.ModuliSpace x y × Y.ModuliSpace y z :=
  ⟨Quot.mk _ ⟨β.withForm t.middle, t.isInstanton_left.2.1⟩,
    Quot.mk _ ⟨_, t.isInstanton_left, t.hasIndex_left, hx, rfl⟩,
    Quot.mk _ ⟨_, t.isInstanton_right, t.hasIndex_right, rfl, hz⟩⟩

/-- Pairs of classes of instantons. -/
private theorem mk_eq_iff {T : X.ZeroInstanton x y} {T' : Y.ZeroInstanton y z}
    {T₁ : X.ZeroInstanton x y'} {T₁' : Y.ZeroInstanton y' z} :
    (⟨y, Quot.mk _ T, Quot.mk _ T'⟩ : Σ y, X.ModuliSpace x y × Y.ModuliSpace y z) =
        ⟨y', Quot.mk _ T₁, Quot.mk _ T₁'⟩ ↔
      (∃ τ, T.1.1.IsIso T₁.1.1 τ) ∧ ∃ τ, T'.1.1.IsIso T₁'.1.1 τ := by
  refine ⟨fun h => ?_, fun ⟨⟨τ, hτ⟩, τ', hτ'⟩ => ?_⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq h)
    exact ⟨((equivalence_isIso (A := X.atlas)).comap fun T : X.ZeroInstanton x y =>
      T.1.1).eqvGen_iff.1 (Quot.eqvGen_exact h1), ((equivalence_isIso (A := Y.atlas)).comap
        fun T : Y.ZeroInstanton y z => T.1.1).eqvGen_iff.1 (Quot.eqvGen_exact h2)⟩
  · obtain ⟨h1, h2, -, h3⟩ := T.2
    obtain ⟨h1', h2', -, h3'⟩ := T₁.2
    obtain ⟨-, -, ρ, -, -, -, hρ, -⟩ := X.exists_static h2.1 h2'.1 hτ
    obtain rfl : y = y' := h3.symm.trans ((Quot.sound ⟨ρ, hρ⟩).trans h3')
    exact congrArg _ (Prod.ext (Quot.sound ⟨τ, hτ⟩) (Quot.sound ⟨τ', hτ'⟩))

omit [CompactSpace M] in
/-- They make up a joined bundle. -/
theorem joinOn_classes (hj : h.IsJoined c₁ β c₂ c) (t : Pair X Y α β γ c₁ c₂)
    (hx : t.source = x) (hz : t.target = z) :
    h.JoinOn c (t.classes hx hz).2.1 (t.classes hx hz).2.2 :=
  ⟨_, _, c, rfl, rfl, rfl, ⟨⟨hj.1.1, hj.1.2, hj.1.3⟩, ⟨hj.2.1, hj.2.2, hj.2.3⟩, hj.3, hj.4, hj.5⟩,
    .refl c⟩

/-- Isomorphic pairs have the same classes. -/
theorem classes_eq_iff {d₁ : MarkedConnection X.atlas U₁ w₁} {d₂ : MarkedConnection Y.atlas U₂ w₂}
    {t : Pair X Y α β γ c₁ c₂} {t' : Pair X Y α β γ d₁ d₂} {hx : t.source = x} {hz : t.target = z}
    {hx' : t'.source = x} {hz' : t'.target = z} : t.classes hx hz = t'.classes hx' hz' ↔
      (∃ τ, (c₁.withForm t.left).IsIso (d₁.withForm t'.left) τ) ∧
        ∃ τ, (c₂.withForm t.right).IsIso (d₂.withForm t'.right) τ := mk_eq_iff

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **All pairs which make up the bundle** of `c` are isomorphic to such. -/
theorem exists_classes_eq [Nonempty M] (ha : ∀ i, Convex ℝ (a.atlas.domain i))
    (hb : ∀ i, Convex ℝ (b.atlas.domain i)) (hd : ∀ i, Convex ℝ (d.atlas.domain i))
    (hα : X.left.IsAsymptotic c₁ α (Iic (-1))) (hβ : X.right.IsAsymptotic c₁ β (Ici 2))
    (hβ' : Y.left.IsAsymptotic c₂ β (Iic (-1))) (hγ : Y.right.IsAsymptotic c₂ γ (Ici 2))
    (hj : h.IsJoined c₁ β c₂ c) {p : Σ y, X.ModuliSpace x y × Y.ModuliSpace y z}
    (hp : h.JoinOn c p.2.1 p.2.2) :
    ∃ (t : Pair X Y α β γ c₁ c₂) (hx : t.source = x) (hz : t.target = z), t.classes hx hz = p := by
  obtain ⟨y, q, q'⟩ := p
  obtain ⟨T, T', c', rfl, rfl, e, hj', hc⟩ := show h.JoinOn c q q' from hp
  obtain ⟨hT, hTi, hTx, -⟩ := T.2
  obtain ⟨hT', hTi', -, hTz⟩ := T'.2
  obtain ⟨τ₁, τ₂, σ, r, h1, h2, hσ, h3, h4⟩ := h.exists_isBundleIso_parts hj hj' hc
  obtain ⟨B₁, α₁, β₁, τ, hτ⟩ := CylinderCobordism.exists_isStaticIso_of_isBundleIso ha hb hα hβ
    hTi.1.isOverEnds h1.1 h1.2 neg_one_lt_zero (t' := max r 1 + 1)
      ((le_max_right r 1).trans_lt (lt_add_one _))
  obtain ⟨B₂, β₂, γ₁, τ', hτ'⟩ := CylinderCobordism.exists_isStaticIso_of_isBundleIso hb hd hβ' hγ
    hTi'.1.isOverEnds h2.1 h2.2 (t := -(max r 0 + 1))
      (neg_neg_of_pos ((le_max_right r 0).trans_lt (lt_add_one _))) one_lt_two
  obtain rfl : β₁ = β₂ := Subtype.ext <| eq_of_carries hτ.isIso_right.1 (fun i x hx =>
    (h3 i _ ((le_max_left r 1).trans_lt (lt_add_one _)) x hx).trans
      (h4 i _ (neg_lt_neg ((le_max_left r 0).trans_lt (lt_add_one _))) x hx).symm) β₁.2 β₂.2
    hτ.isIso_right.2.1 (e ▸ hτ'.isIso_left.2.1)
  exact ⟨⟨B₁, α₁, β₁, B₂, γ₁, hτ.symm.isInstanton hT, hτ.symm.hasIndex hTi,
    hτ'.symm.isInstanton hT', hτ'.symm.hasIndex hTi'⟩, (Quot.sound ⟨_, hτ.isIso_left⟩).trans hTx,
      (Quot.sound ⟨_, hτ'.isIso_right⟩).trans hTz, mk_eq_iff.2 ⟨⟨_, hτ.isIso⟩, _, hτ'.isIso⟩⟩

end Pair

attribute [local instance] borel

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hd : ∀ i, Convex ℝ (d.atlas.domain i)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  {T'' : SliceTerm (markedSlice d.metric d.isOriented hd γ).quaternions}
  {hα : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ : X.right.IsAsymptotic c₁ β (Ici 2)}
  {hβ' : Y.left.IsAsymptotic c₂ β (Iic (-1))} {hγ : Y.right.IsAsymptotic c₂ γ (Ici 2)}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hY : ∀ i, Convex ℝ (Y.atlas.domain i)} {δ : ℝ}

section Solutions

variable (haf : Official.IsFree a) (hbf : Official.IsFree b) (hdf : Official.IsFree d)
  (hg : X.IsGoodUpTo 0) (hg' : Y.IsGoodUpTo 0)
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hT'' : IsTermOf d.metric d.isOriented hd d.perturbation γ.spin γ.isConnection T'')
  (hN : ((markedSlice a.metric a.isOriented ha α).datum T).IsMorse)
  (hN' : ((markedSlice b.metric b.isOriented hb β).datum T').IsMorse)
  (hN'' : ((markedSlice d.metric d.isOriented hd γ).datum T'').IsMorse) (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (h0' : ∀ s ≤ δ, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
    Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
  {m₁ : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {m₂ : (Y.bifoldEnds hb hd hβ' hγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ}
  {Q₁ : Family m₁.bundle Unit} (hQ₁ : Q₁.metric () = 1) (hQ₁c : Q₁.IsCylindrical m₁.ends)
  (hQ₁t : m₁.IsTermOf (Q₁.term ()) (X.endTerm ha hb α β)) {Q₂ : Family m₂.bundle Unit}
  (hQ₂ : Q₂.metric () = 1) (hQ₂c : Q₂.IsCylindrical m₂.ends)
  (hQ₂t : m₂.IsTermOf (Q₂.term ()) (Y.endTerm hb hd β γ))
  {W₁ : m₁.bundle.Ends
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _))
  {W₂ : m₂.bundle.Ends
    (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
    (Sum.elim (fun _ => -1) fun _ => 1)}
  (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _)) {x : T.CriticalClass}
  {z : T''.CriticalClass}

include haf hdf hg hg' hT' hN hN' hN'' hδ h0 h0' hQ₁ hQ₁t hQ₂ hQ₂t hW₁ hW₂ in
/-- Pairs of instantons are pairs of solutions. -/
theorem mem_orbitPairs (t : Pair X Y α β γ c₁ c₂) (hx : t.source = toClass hT x)
    (hz : t.target = toClass hT'' z) : (Quot.mk _ (m₁.read (t.left.1 - m₁.form)),
      Quot.mk _ (m₂.read (t.right.1 - m₂.form))) ∈
        LongNeck.orbitPairs W₁ W₂ Q₁ Q₂ (X.endGroup ha hb α β (.inr 0))
          (fun _ => X.endGroup ha hb α β (.inl 0)) (fun _ => Y.endGroup hb hd β γ (.inr 0))
            (fun _ => SliceDatum.orbit _ x) fun _ => SliceDatum.orbit _ z := by
  let zα : {A // T.IsCritical A} :=
    ⟨_, (isCritical_toForm_iff _ _ _ α.isConnection hT t.start.2).2 t.isInstanton_left.1⟩
  let zβ : {A // T'.IsCritical A} :=
    ⟨_, (isCritical_toForm_iff _ _ _ β.isConnection hT' t.middle.2).2 t.isInstanton_left.2.1⟩
  let zγ : {A // T''.IsCritical A} :=
    ⟨_, (isCritical_toForm_iff _ _ _ γ.isConnection hT'' t.stop.2).2 t.isInstanton_right.2.1⟩
  let z₁ (e) : {A // (X.sliceTerm ha hb T T' e).IsCritical A} := match e with
    | .inl _ => zα
    | .inr _ => zβ
  let z₂ (e) : {A // (Y.sliceTerm hb hd T' T'' e).IsCritical A} := match e with
    | .inl _ => zβ
    | .inr _ => zγ
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := X.isRegular_read hT hT' hN.isRegular hN'.isRegular hδ h0 m₁ hQ₁ hQ₁t
    (Y := z₁) (fun | .inl _ => rfl | .inr _ => rfl) hg t.isInstanton_left t.hasIndex_left
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := Y.isRegular_read hT' hT'' hN'.isRegular hN''.isRegular hδ h0' m₂ hQ₂
    hQ₂t (Y := z₂) (fun | .inl _ => rfl | .inr _ => rfl) hg' t.isInstanton_right t.hasIndex_right
  refine ⟨fun _ => ⟦zα⟧, fun _ => ⟦zγ⟧, fun _ => ⟦zβ⟧, _, _,
    fun _ => (haf.orbit_eq_iff hT).2 ((toClass_eq_mk hT t.isInstanton_left.1 rfl).trans hx),
    fun _ => (hdf.orbit_eq_iff hT'').2 ((toClass_eq_mk hT'' t.isInstanton_right.2.1 rfl).trans hz),
    ⟨⟨h1, ?_, trivial⟩, ⟨h5, ?_, trivial⟩, h2, h6, Sum.rec (fun _ => zβ.1) fun _ => zα.1,
      Sum.rec (fun _ => zβ.1) fun _ => zγ.1, ?_, ?_, fun _ => rfl⟩, rfl⟩
  · refine (hW₁.withLimits_eq (x := fun e => ⟦z₁ e⟧) ?_).symm.subset h4
    exact fun | .inl 0 => .rfl | .inr 0 => .rfl
  · refine (hW₂.withLimits_eq (x := fun e => ⟦z₂ e⟧) ?_).symm.subset h8
    exact fun | .inl 0 => .rfl | .inr 0 => .rfl
  · refine (hW₁.isAsymptotic_iff (B := fun e => (z₁ e).1) ?_).2 h3
    exact fun | .inl 0 => .rfl | .inr 0 => .rfl
  · refine (hW₂.isAsymptotic_iff (B := fun e => (z₂ e).1) ?_).2 h7
    exact fun | .inl 0 => .rfl | .inr 0 => .rfl

include hN hN' hδ h0 hQ₁ hQ₁c hQ₁t in
/-- **Solutions on one part** are instantons, up to automorphisms. -/
private theorem exists_isInstanton
    {u : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).CriticalClass}
    {A : Bifold X.atlas → PropertyP.FormSpace} (hA : (Q₁.problem fun _ _ => ()).IsSolution ((), A))
    (hr : (Q₁.problem fun _ _ => ()).IsRegular ((), A)) (hu : A ∈ m₁.ends.withLimits u)
    {B : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).Slice →
      PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : m₁.ends.IsAsymptotic A B) :
    ∃ (t : {B // c₁.bundle.IsConnection B}) (α₁ : {A // α.bundle.IsConnection A})
      (β₁ : {A // β.bundle.IsConnection A})
      (h : X.IsInstanton (c₁.withForm t, α.withForm α₁, β.withForm β₁)),
        X.HasIndex (c₁.withForm t, α.withForm α₁, β.withForm β₁) 0 ∧
          m₁.bundle.IsGaugeEquivalent A (m₁.read (t.1 - m₁.form)) ∧
          α₁.1 = α.form + ofForm a.metric ha α.bundle (B (.inl 0)) ∧
          β₁.1 = β.form + ofForm b.metric hb β.bundle (B (.inr 0)) ∧
          toClass hT (u (.inl 0)) = Quot.mk _ ⟨α.withForm α₁, h.1⟩ ∧
          toClass hT' (u (.inr 0)) = Quot.mk _ ⟨β.withForm β₁, h.2.1⟩ := by
  obtain ⟨-, Y, hY, rfl, hA'⟩ := QuaternionBundle.Ends.exists_isCritical_of_isSolution
    (W := m₁.ends) hQ₁c (Theory.isCondition_of_subsingleton m₁.bundle.theory fun (_ : Unit) _ => ())
      (fun | .inl _ => hN | .inr _ => hN') hA hu (.refl _) hB
  let α₁ : {A // α.bundle.IsConnection A} := ⟨_, isConnection_add_ofForm a.metric a.isOriented ha
    α.isConnection (Y (.inl 0)).2.1⟩
  let β₁ : {A // β.bundle.IsConnection A} := ⟨_, isConnection_add_ofForm b.metric b.isOriented hb
    β.isConnection (Y (.inr 0)).2.1⟩
  have e₁ := toForm_add_ofForm_sub a.metric a.isOriented ha α.isConnection (Y (.inl 0)).2.1
  have e₂ := toForm_add_ofForm_sub b.metric b.isOriented hb β.isConnection (Y (.inr 0)).2.1
  obtain ⟨t, h1, h2, h3⟩ := X.exists_isInstanton_of_mem_near hT hT' hN.isRegular hN'.isRegular hδ
    h0 m₁ hQ₁ hQ₁c hQ₁t (Y := Y) (α₁ := α₁) (β₁ := β₁)
      (fun | .inl 0 => e₁.symm | .inr 0 => e₂.symm) hA hr hA'
  exact ⟨t, α₁, β₁, h1, h2, h3, by rw [← hY], by rw [← hY],
    toClass_eq_mk hT (α := α₁) h1.1 e₁.symm, toClass_eq_mk hT' (α := β₁) h1.2.1 e₂.symm⟩

include haf hbf hdf hT' hN hN' hN'' hδ h0 h0' hQ₁ hQ₁c hQ₁t hQ₂ hQ₂c hQ₂t hW₁ hW₂ in
/-- Pairs of solutions are pairs of instantons, up to automorphisms. -/
theorem exists_pair {p} (hp : p ∈ LongNeck.orbitPairs W₁ W₂ Q₁ Q₂
    (X.endGroup ha hb α β (.inr 0)) (fun _ => X.endGroup ha hb α β (.inl 0))
      (fun _ => Y.endGroup hb hd β γ (.inr 0)) (fun _ => SliceDatum.orbit _ x)
        fun _ => SliceDatum.orbit _ z) : ∃ t : Pair X Y α β γ c₁ c₂,
      t.source = toClass hT x ∧ t.target = toClass hT'' z ∧
        (Quot.mk _ (m₁.read (t.left.1 - m₁.form)), Quot.mk _ (m₂.read (t.right.1 - m₂.form))) =
          p := by
  obtain ⟨x', z', u, A, A', hx, hz, ⟨h1, h2, h3, h4, b₁, b₂, hb₁, hb₂, hb'⟩, rfl⟩ := hp
  obtain ⟨B₁, α₁, β₁, h5, h6, h7, -, e₁, k₁, -⟩ := exists_isInstanton hT hT' hN hN' hδ h0 hQ₁ hQ₁c
    hQ₁t (u := fun | .inl _ => x' 0 | .inr _ => u 0)
      (B := fun | .inl _ => b₁ (.inr 0) | .inr _ => b₁ (.inl 0)) h1.1 h3
        ((hW₁.withLimits_eq fun | .inl 0 => .rfl | .inr 0 => .rfl).subset h1.2.1)
          ((hW₁.isAsymptotic_iff fun | .inl 0 => .rfl | .inr 0 => .rfl).1 hb₁)
  obtain ⟨B₂, β₂, γ₁, h8, h9, h10, e₂, -, -, k₂⟩ := exists_isInstanton hT' hT'' hN' hN'' hδ h0' hQ₂
    hQ₂c hQ₂t (u := fun | .inl _ => u 0 | .inr _ => z' 0)
      (B := fun | .inl _ => b₂ (.inl 0) | .inr _ => b₂ (.inr 0)) h2.1 h4
        ((hW₂.withLimits_eq fun | .inl 0 => .rfl | .inr 0 => .rfl).subset h2.2.1)
          ((hW₂.isAsymptotic_iff fun | .inl 0 => .rfl | .inr 0 => .rfl).1 hb₂)
  obtain rfl : β₁ = β₂ := Subtype.ext (e₁.trans ((congrArg _ (congrArg _ (hb' 0))).trans e₂.symm))
  refine ⟨⟨B₁, α₁, β₁, B₂, γ₁, h5, h6, h8, h9⟩, k₁.symm.trans ((haf.orbit_eq_iff hT).1 (hx 0)),
    k₂.symm.trans ((hdf.orbit_eq_iff hT'').1 (hz 0)), Prod.ext (Quot.sound ?_) (Quot.sound ?_)⟩
  · exact (QuaternionBundle.isGaugeEquivalent_coarsen_iff
      (QuaternionBundle.innerAutomorphisms_le_symmetries (W := W₁) (Sum.rec
        (fun _ => (X.isSymmetryGroup_endGroup haf hbf hT hT' (.inr 0)).innerAutomorphisms_le)
          fun _ => (X.isSymmetryGroup_endGroup haf hbf hT hT' (.inl 0)).innerAutomorphisms_le))
      ((X.isSolution_read_iff ha hb hX hα hβ hT hT' hδ h0 m₁ h6.1 hQ₁ hQ₁t).2 h5).1 h1.1.1).1
        (.rel _ _ (.inl h7.symm))
  · exact (QuaternionBundle.isGaugeEquivalent_coarsen_iff
      (QuaternionBundle.innerAutomorphisms_le_symmetries (W := W₂) (Sum.rec
        (fun _ => (Y.isSymmetryGroup_endGroup hbf hdf hT' hT'' (.inl 0)).innerAutomorphisms_le)
          fun _ => (Y.isSymmetryGroup_endGroup hbf hdf hT' hT'' (.inr 0)).innerAutomorphisms_le))
      ((Y.isSolution_read_iff hb hd hY hβ' hγ hT' hT'' hδ h0' m₂ h9.1 hQ₂ hQ₂t).2 h8).1 h2.1.1).1
        (.rel _ _ (.inl h10.symm))

end Solutions

/-- **Pairs of instantons on the parts of a composite** which make up one marked bundle are pairs of
solutions with the same limit on the neck, modulo automorphisms. -/
theorem hasEntries_chainMapOn (hj : h.IsJoined c₁ β c₂ c) (haf : Official.IsFree a)
    (hbf : Official.IsFree b) (hdf : Official.IsFree d) (hg : X.IsGoodUpTo 0) (hg' : Y.IsGoodUpTo 0)
    {C : Set (Bifold X.atlas)} (hC : X.IsMarkedRegion C) {C' : Set (Bifold Y.atlas)}
    (hC' : Y.IsMarkedRegion C')
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hT'' : IsTermOf d.metric d.isOriented hd d.perturbation γ.spin γ.isConnection T'')
    (hN : ((markedSlice a.metric a.isOriented ha α).datum T).IsMorse)
    (hN' : ((markedSlice b.metric b.isOriented hb β).datum T').IsMorse)
    (hN'' : ((markedSlice d.metric d.isOriented hd γ).datum T'').IsMorse) (hδ : 0 < δ)
    (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
    (h0' : ∀ s ≤ δ, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
      Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
    {m₁ : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
    {m₂ : (Y.bifoldEnds hb hd hβ' hγ).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ}
    {Q₁ : Family m₁.bundle Unit} (hQ₁ : Q₁.metric () = 1) (hQ₁c : Q₁.IsCylindrical m₁.ends)
    (hQ₁t : m₁.IsTermOf (Q₁.term ()) (X.endTerm ha hb α β)) {Q₂ : Family m₂.bundle Unit}
    (hQ₂ : Q₂.metric () = 1) (hQ₂c : Q₂.IsCylindrical m₂.ends)
    (hQ₂t : m₂.IsTermOf (Q₂.term ()) (Y.endTerm hb hd β γ))
    {W₁ : m₁.bundle.Ends
      (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
        fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
      (Sum.elim (fun _ => 1) fun _ => -1)}
    (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _))
    {W₂ : m₂.bundle.Ends
      (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
        fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
      (Sum.elim (fun _ => -1) fun _ => 1)}
    (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _)) :
    HasEntries (toClass hT) (toClass hT'') (h.chainMapOn c) fun x z =>
      ((LongNeck.orbitPairs W₁ W₂ Q₁ Q₂ (X.endGroup ha hb α β (.inr 0))
        (fun _ => X.endGroup ha hb α β (.inl 0)) (fun _ => Y.endGroup hb hd β γ (.inr 0))
          (fun _ => SliceDatum.orbit _ x) (fun _ => SliceDatum.orbit _ z)).ncard : ZMod 2) := by
  have : Finite T''.CriticalClass := hN''.finite
  have hp {x z} (p : {p : Σ y, X.ModuliSpace x y × Y.ModuliSpace y z // h.JoinOn c p.2.1 p.2.2}) :=
    Pair.exists_classes_eq ha hb hd hα hβ hβ' hγ hj p.2
  have h1 := hW₁.symmetries_eq (G := X.endGroup ha hb α β)
    (G' := Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun _ => X.endGroup ha hb α β (.inl 0))
      fun | .inl 0 => .rfl | .inr 0 => .rfl
  have h2 := hW₂.symmetries_eq (G := Y.endGroup hb hd β γ)
    (G' := Sum.rec (fun _ => X.endGroup ha hb α β (.inr 0)) fun _ => Y.endGroup hb hd β γ (.inr 0))
      fun | .inl 0 => .rfl | .inr 0 => .rfl
  refine hasEntries_linearCombination (Q := fun x z =>
    {p : Σ y, X.ModuliSpace x y × Y.ModuliSpace y z // h.JoinOn c p.2.1 p.2.2}) (fun x z => ?_)
      (fun x z p => ?_) fun x z p => ?_
  · let V := {t : Pair X Y α β γ c₁ c₂ // t.source = toClass hT x ∧ t.target = toClass hT'' z}
    let f (t : V) : {p : Σ y, X.ModuliSpace (toClass hT x) y × Y.ModuliSpace y (toClass hT'' z) //
        h.JoinOn c p.2.1 p.2.2} := ⟨_, t.1.joinOn_classes hj t.2.1 t.2.2⟩
    let g (t : V) : LongNeck.orbitPairs W₁ W₂ Q₁ Q₂ (X.endGroup ha hb α β (.inr 0))
        (fun _ => X.endGroup ha hb α β (.inl 0)) (fun _ => Y.endGroup hb hd β γ (.inr 0))
          (fun _ => SliceDatum.orbit _ x) fun _ => SliceDatum.orbit _ z :=
      ⟨_, mem_orbitPairs haf hdf hg hg' hT hT' hT'' hN hN' hN'' hδ h0 h0' hQ₁ hQ₁t hQ₂ hQ₂t hW₁ hW₂
        t.1 t.2.1 t.2.2⟩
    have hf : f.Surjective := fun p => by
      obtain ⟨t, hx, hz, e⟩ := hp p
      exact ⟨⟨t, hx, hz⟩, Subtype.ext e⟩
    have hg : g.Surjective := fun p => by
      obtain ⟨t, hx, hz, e⟩ := exists_pair haf hbf hdf hT hT' hT'' hN hN' hN'' hδ h0 h0' hQ₁ hQ₁c
        hQ₁t hQ₂ hQ₂c hQ₂t hW₁ hW₂ p.2
      exact ⟨⟨t, hx, hz⟩, Subtype.ext e⟩
    have hb₁ (t : V) :=
      (X.exists_read_mem_withLimits ha hb hX hα hβ hT hT' m₁ t.1.hasIndex_left.1).1
    have hb₂ (t : V) :=
      (Y.exists_read_mem_withLimits hb hd hY hβ' hγ hT' hT'' m₂ t.1.hasIndex_right.1).1
    refine congrArg Nat.cast (Eq.trans (Nat.card_congr
      ((Setoid.quotientKerEquivOfSurjective f hf).symm.trans ((Quotient.congrRight fun t t' =>
        ?_).trans (Setoid.quotientKerEquivOfSurjective g hg)))) (Nat.card_coe_set_eq _))
    show f t = f t' ↔ g t = g t'
    refine Subtype.ext_iff.trans ((Pair.classes_eq_iff (hx := t.2.1) (hz := t.2.2)
      (hx' := t'.2.1) (hz' := t'.2.2)).trans ((and_congr
        (X.exists_isIso_withForm_iff haf hbf m₁ hC.exists_motion (hb₁ t) (hb₁ t'))
          (Y.exists_isIso_withForm_iff hbf hdf m₂ hC'.exists_motion (hb₂ t) (hb₂ t'))).trans ?_))
    rw [← h1, ← h2]
    exact Iff.symm (Subtype.ext_iff.trans (Prod.ext_iff.trans (and_congr
      (Quot.eq.trans (QuaternionBundle.equivalence_areSymmetric.eqvGen_iff.trans ⟨.symm, .symm⟩))
        (Quot.eq.trans
          (QuaternionBundle.equivalence_areSymmetric.eqvGen_iff.trans ⟨.symm, .symm⟩)))))
  · obtain ⟨t, hx, -⟩ := hp p
    exact ⟨_, (toClass_eq_mk hT (X := ⟨_, (isCritical_toForm_iff _ _ _ α.isConnection hT
      t.start.2).2 t.isInstanton_left.1⟩) t.isInstanton_left.1 rfl).trans hx⟩
  · obtain ⟨t, -, hz, -⟩ := hp p
    exact ⟨_, (toClass_eq_mk hT'' (X := ⟨_, (isCritical_toForm_iff _ _ _ γ.isConnection hT''
      t.stop.2).2 t.isInstanton_right.2.1⟩) t.isInstanton_right.2.1 rfl).trans hz⟩

end FurtherProofs.FoamMaps.Composite

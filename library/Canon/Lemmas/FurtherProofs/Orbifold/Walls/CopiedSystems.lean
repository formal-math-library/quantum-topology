/-
Systems of families of equations on the parts of a cube which are copies of given families.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedNecks
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeFamilies

/-!
# Copies of systems

The walls along the links of a cube correspond to walls in another four-orbifold.  Between these
there are families of equations, which are joined from each other near their faces.  Their copies
are a system of the cube, and they have the same numbers of solutions, up to one sign for each pair
of links.  The signs of the necks change in the same way.

## Main results

* `FurtherProofs.Orbifold.isCompleteAlong_cocompact`,
  `FurtherProofs.Orbifold.isComplete_of_isJoinedAlong`: families which are joined near their faces
  are complete.
* `FurtherProofs.Orbifold.WallPart.Neck.isJoinedAlong_of_isCopyAt`: **joined copies**.
* `FurtherProofs.Orbifold.CubeParts.exists_isSystem`: **copies of systems**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab valueTurn_one)
open FurtherProofs.PropertyP (valueTurn)
open FurtherProofs.SingularCube

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r b c : ℝ} {L : Slab r}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M'} {G : T'.Stretch}
  {O : Set M}

namespace WallPart

variable {κ κ₁ κ₂ κ' κ'' : Type} [Finite κ] [Finite κ₁] [Finite κ₂] {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r}
  {w' : ∀ k, Wall F' (N k) r} {w₁' : ∀ k, Wall F' (N₁ k) r} {w₂' : ∀ k, Wall F' (N₂ k) r}
  {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {X' : WallPart w' ε}
  {Y' : WallPart w₁' ε₁} {Z' : WallPart w₂' ε₂} {K : SliceDatum (𝓡 3)} {u : Wall F K r}
  {u' : Wall F' K r} {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ}
  {ε'' : κ'' → ℝ} {a : κ' ⊕ κ'' ≃ κ} {a₁ : Unit ⊕ κ' ≃ κ₁} {a₂ : Unit ⊕ κ'' ≃ κ₂}
  {Λ Λ₁ Λ₂ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]

/-- **Copies of joined families** are joined from the copies on both sides of the neck. -/
theorem Neck.isJoinedAlong_of_isCopyAt {n : X.Neck Y Z u N' N'' ε' ε'' a a₁ a₂}
    {n' : X'.Neck Y' Z' u' N' N'' ε' ε'' a a₁ a₂} (hX : X'.IsReplica X i C)
    (hF : F'.IsReplica F i U C G) (hu : u'.IsReplica u i C) (hK : K.IsMorse) (hc : 2 ≤ c)
    (hr : c + 2 ≤ r) (hL : c ≤ L.lower) (hL' : L.upper + c ≤ 2 * r)
    (hCO : ∀ x ∈ C, x ∈ X'.part → i x ∈ O) {P : Family X.bundle Λ} {P' : Family X'.bundle Λ}
    (hPP' : ∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) →
      ∀ l, P'.IsCopyAt l P l j {x | (x : M) ∉ O} fun x => G.toFun x)
    {V : Family Y.bundle Λ₁} {V' : Family Y'.bundle Λ₁} (hV : V'.IsIn Y'.ends Y'.late Y'.data)
    (hVc : V'.IsCylindricalAfter Y'.ends c)
    (hVV' : ∀ {j : Y'.part → Y.part}, (∀ x, (j x : M) = i x) →
      ∀ l, V'.IsCopyAt l V l j {x | (x : M) ∉ O} fun x => G.toFun x)
    {Q : Family Z.bundle Λ₂} {Q' : Family Z'.bundle Λ₂} (hQ : Q'.IsIn Z'.ends Z'.late Z'.data)
    (hQc : Q'.IsCylindricalAfter Z'.ends c)
    (hQQ' : ∀ {j : Z'.part → Z.part}, (∀ x, (j x : M) = i x) →
      ∀ l, Q'.IsCopyAt l Q l j {x | (x : M) ∉ O} fun x => G.toFun x)
    {e : ((Λ₁ × Λ₂) × ℝ) ≃L[ℝ] Λ} {g : Λ₁ × Λ₂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : n.IsJoinedAlong L P V Q e g) : n'.IsJoinedAlong L P' V' Q' e g := by
  obtain ⟨R, -, -, h1⟩ := n'.exists_isJoinedAlong L hK (by linarith) hr hL hL'
    (fun k A hA t y ht => X'.isSliceTermAfter k A hA t y (by linarith)) hV hVc hQ hQc e hg
  have hr₀ : 0 ≤ r := by linarith
  obtain ⟨j, G', h2, hj, -⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr₀
  have hY := n.isReplica_left n' hX hu
  have hZ := n.isReplica_right n' hX hu
  obtain ⟨jY, -, -, hjY, -⟩ := Y'.exists_isEquivalence Y hF hY.isReplica hY.mem_source
    hY.mem_target hr₀
  obtain ⟨jZ, -, -, hjZ, -⟩ := Z'.exists_isEquivalence Z hF hZ.isReplica hZ.mem_source
    hZ.mem_target hr₀
  refine h1.congr ?_
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h1
  refine ⟨max (max t t') 0, fun l hl => ?_⟩
  have h3 := ht _ ((le_max_left _ _).trans ((le_max_left _ _).trans hl)) (e.symm l).1.1
    (e.symm l).1.2
  have h4 := ht' _ ((le_max_right _ _).trans ((le_max_left _ _).trans hl)) (e.symm l).1.1
    (e.symm l).1.2
  rw [Prod.mk.eta, faceMap_faceTime] at h3 h4
  exact h2.coincidesAt_of_isCopyAt (fun x hx => not_not.2 ((hj x).symm ▸ hCO x hx x.2)) (hPP' hj l)
    (Joins.isCopyAt (n := n) (n' := n') h3 h4 (by linarith) ((le_max_right _ _).trans hl) hu
      (fun x => ⟨hX.mem_source x, hj x⟩) hjY hjZ (C := Oᶜ) (fun x hx => hF.metric_eq_one hx)
        (hVV' hjY _) (hQQ' hjZ _))

end WallPart

section Complete

variable {n m : ℕ} {S : (Fin n → Fin (m + 2)) → FloerSlice} {B : Set (Fin n → Fin (m + 2))}
  {w : ∀ v : B, Wall F (S v).datum r} {p : ∀ ⦃v u : B⦄, u < v → Passage (w v) (w u)}
  {a : ∀ ⦃v z u : B⦄ (h : u < z) (h' : z < v), (p (h.trans h')).Neck (p h') (p h)}
  {P : ∀ ⦃v u : B⦄ (h : u < v), Family (p h).bundle (Times (changes v.1 u.1))}

/-- Between links with at most one change in each ball. -/
private theorem isShort_of_le_one {v u : Fin n → Fin (m + 2)} (h : u < v)
    (hv : ∀ i, (v i : ℕ) ≤ 1) : IsShort v u := by
  obtain ⟨-, i, -⟩ := Pi.lt_def.1 h
  let k : Fin n := ⟨n - 1, by have := i.2; omega⟩
  have hk {u : Fin n → Fin (m + 2)} (hu : ∀ i, (u i : ℕ) ≤ 1) : u ∈ tower (m + 1) k :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i _ => hu i, fun i hi => by
      have h1 : n - 1 < i := hi
      have := i.2
      omega⟩
  exact ⟨k, hk hv, hk fun i => (Fin.le_def.1 (h.le i)).trans (hv i), (hv k).trans (by omega)⟩

private theorem order_eq_id {v u : Fin n → Fin (m + 2)} (hv : ∀ i, (v i : ℕ) ≤ 1) :
    order v u = id := funext (order_of_not_isDouble fun z hz => by
  have h1 := hv z.1
  have h2 := hz.eq_add_two
  omega)

/-- **The faces** between links with at most one change in each ball. -/
theorem exists_isFace_of_le_one {v w u : Fin n → Fin (m + 2)} (hv : ∀ i, (v i : ℕ) ≤ 1)
    (h₁ : u < w) (h₂ : w < v) :
    ∃ g, IsFace (changes v w) (changes w u) id (isCut_changes h₁ h₂).equiv g :=
  order_eq_id hv (u := u) ▸ exists_isFace (isShort_of_le_one (h₁.trans h₂) hv) h₁ h₂

private theorem isMorse (N N' : FloerSlice) :
    ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
  Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse

variable (hB : IsLowerSet B) (hB₁ : ∀ v ∈ B, ∀ i, (v i : ℕ) ≤ 1)
  (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hb : 2 ≤ b) (hr : b + 2 ≤ r) (hL : b ≤ L.lower)
  (hL' : L.upper + b ≤ 2 * r)
include hB hB₁ hM hb hr hL hL'

/-- **A family which is joined from complete ones** near its faces looks complete near infinity. -/
theorem isCompleteAlong_cocompact ⦃v u : B⦄ (h : u < v)
    {P : Family (p h).bundle (Times (changes v.1 u.1))}
    (hP : P.IsIn (p h).ends (p h).late (p h).data) {d : ℝ}
    (hPP : ∀ ⦃z : B⦄ (h₁ : u < z) (h₂ : z < v), ∃ g P' P'',
      IsFace (changes v.1 z.1) (changes z.1 u.1) id (isCut_changes h₁ h₂).equiv g ∧
        (p h₂).IsComplete P' b ∧ (p h₁).IsComplete P'' b ∧
          (a h₁ h₂).IsJoinedAlong L P P' P'' (isCut_changes h₁ h₂).equiv fun l => g l + d) :
    P.IsCompleteAlong (p h).ends (cocompact _) := by
  have h4 (z : Fin n → Fin (m + 2)) : ∃ g : Times (changes v.1 z) × Times (changes z u.1) → ℝ,
      ∀ (h₁ : u.1 < z) (h₂ : z < v.1),
        IsFace (changes v.1 z) (changes z u.1) id (isCut_changes h₁ h₂).equiv g ∧
        P.IsCompleteAlong (p h).ends (comap (faceTime (isCut_changes h₁ h₂).equiv g) atTop) := by
    by_cases hz : u.1 < z ∧ z < v.1
    · obtain ⟨g, P', P'', hg, h6, h7, hg'⟩ := hPP (z := ⟨z, hB hz.2.le v.2⟩) hz.1 hz.2
      refine ⟨g, fun h₁ h₂ => ⟨hg, ?_⟩⟩
      rw [← comap_faceTime_add_const _ _ d]
      exact hg'.isCompleteAlong hM (S z).isMorse (isMorse _ _) (by linarith) hr hL hL'
        (fun k A hA t y ht => (p h).isSliceTermAfter k A hA t y (by linarith)) hP.toIsOver
          (hg.contDiff.add contDiff_const) h6 h7
    · exact ⟨0, fun h₁ h₂ => (hz ⟨h₁, h₂⟩).elim⟩
  choose g hg using h4
  have h5 := (cocompact_le_iSup_comap_links (isShort_of_le_one h (hB₁ v v.2)) h (g := g)
    fun w h₁ h₂ => order_eq_id (hB₁ v v.2) ▸ (hg w h₁ h₂).1).trans
      (sup_le le_rfl (iSup_le fun z => by
        have h6 := hB₁ v v.2 z.1.1
        have h7 := z.2.eq_add_two
        omega))
  exact ⟨(eventually_iSup.2 fun z : {z // u.1 < z ∧ z < v.1} =>
    (hg z.1 z.2.1 z.2.2).2.eventually_isRegularTo).filter_mono h5,
      (Family.HasDimensionsAlong.iSup fun z : {z // u.1 < z ∧ z < v.1} =>
        (hg z.1 z.2.1 z.2.2).2.hasDimensionsAlong).mono h5 le_rfl⟩

/-- **Families which are joined near their faces are complete**, if the solutions of small dimension
are regular. -/
theorem isComplete_of_isJoinedAlong
    (hP : ∀ ⦃v u : B⦄ (h : u < v), (P h).IsIn (p h).ends (p h).late (p h).data)
    (hPc : ∀ ⦃v u : B⦄ (h : u < v), (P h).IsCylindricalAfter (p h).ends b)
    (hPr : ∀ ⦃v u : B⦄ (h : u < v) x, ((P h).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (p h).ends.withLimits x} 1)
    {d : ℝ} (hPP : ∀ ⦃v z u : B⦄ (h₁ : u < z) (h₂ : z < v), ∃ g,
      IsFace (changes v.1 z.1) (changes z.1 u.1) id (isCut_changes h₁ h₂).equiv g ∧
        (a h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁) (isCut_changes h₁ h₂).equiv
          fun l => g l + d) ⦃v u : B⦄ (h : u < v) : (p h).IsComplete (P h) b := by
  obtain ⟨k, hk⟩ : ∃ k, (changes v.1 u.1).card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v u with | _ k ih => ?_
  refine ⟨hP h, hPc h, hPr h, (isCompleteAlong_cocompact (a := a) (d := d) hB hB₁ hM hb hr hL hL' h
    (hP h) fun z h₁ h₂ => ?_).hasDimensionsAlong⟩
  obtain ⟨g, hg, hg'⟩ := hPP h₁ h₂
  exact ⟨g, _, _, hg, ih _ (hk ▸ card_changes_left_lt h₁ h₂) h₂ rfl,
    ih _ (hk ▸ card_changes_right_lt h₁ h₂) h₁ rfl, hg'⟩

end Complete

namespace CubeParts

variable {n m : ℕ} {S : (Fin n → Fin (m + 2)) → FloerSlice} {H : Fin n × Fin m → FloerSlice}
  {K : ∀ v, Wall F' (S v).datum r} {J : ∀ z, Wall F' (H z).datum r} {Y : CubeParts K J}
  {B : Set (Fin n → Fin (m + 2))} {w : ∀ v : B, Wall F (S v).datum r}
  {p : ∀ ⦃v u : B⦄, u < v → Passage (w v) (w u)}
  {a : ∀ ⦃v z u : B⦄ (h : u < z) (h' : z < v), (p (h.trans h')).Neck (p h') (p h)}
  {P : ∀ ⦃v u : B⦄ (h : u < v), Family (p h).bundle (Times (changes v.1 u.1))}

/-- **Copies of systems.**  The links in `B`, with at most one change in each ball, have walls `w`
in another four-orbifold, which correspond to those of the cube.  Families between these walls
which are joined near their faces have copies which are a system of the cube.  Their numbers of
solutions and the signs of the necks are the same, up to the signs `e`. -/
theorem exists_isSystem (hB : IsLowerSet B) (hB₁ : ∀ v ∈ B, ∀ i, (v i : ℕ) ≤ 1)
    (hF : F'.IsReplica F i U C G) (hw : ∀ v : B, (K v).IsReplica (w v) i C)
    (hs : ∀ ⦃v u : B⦄ (h : u < v), ∀ x ∈ (Y.passage h).part, x ∈ i.source)
    (ht : ∀ ⦃v u : B⦄ (h : u < v), ∀ x ∈ (p h).part, x ∈ i.target)
    (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M') (hO : IsOpen O) (hCO : ∀ x ∈ C, i x ∈ O)
    (hOw : ∀ x ∈ O, ∀ v, x ∉ (w v).core) (hb : 3 ≤ b) (hr : b + 2 ≤ r) (hL : b ≤ L.lower)
    (hL' : L.upper + b ≤ 2 * r)
    (hP : ∀ ⦃v u : B⦄ (h : u < v), (P h).IsIn (p h).ends (p h).late ((p h).dataOff O))
    (hPc : ∀ ⦃v u : B⦄ (h : u < v), (P h).IsCylindricalAfter (p h).ends b)
    (hPr : ∀ ⦃v u : B⦄ (h : u < v) x, ((P h).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (p h).ends.withLimits x} 1)
    {d : ℝ} (hd : 0 ≤ d) (hPP : ∀ ⦃v z u : B⦄ (h₁ : u < z) (h₂ : z < v), ∃ g,
      IsFace (changes v.1 z.1) (changes z.1 u.1) id (isCut_changes h₁ h₂).equiv g ∧
        (a h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁) (isCut_changes h₁ h₂).equiv
          fun l => g l + d) :
    ∃ (Q : ∀ ⦃v u⦄ (h : u < v), Family (Y.passage h).bundle (Times (changes v u)))
      (hQ : Y.IsSystem L b B Q) (e : ∀ ⦃v u : B⦄, u < v → ℤˣ),
      (∀ ⦃v u : B⦄ (h : u < v) (hP : (p h).IsComplete (P h) b) x y,
        (Y.passage h).number (hQ.isComplete h v.2) x y = e h * (p h).number hP x y) ∧
      ∀ ⦃v z u : B⦄ (h₁ : u < z) (h₂ : z < v) χ, (a h₁ h₂).IsSign L χ →
        (Y.neck h₁ h₂).IsSign L fun t => e (h₁.trans h₂) * e h₁ * e h₂ * χ t := by
  have hr₀ : 0 ≤ r := by linarith
  have hX ⦃v u : B⦄ (h : u < v) : (Y.passage h).IsReplica (p h).toWallPart i C :=
    ⟨Sum.rec (fun _ => hw v) fun _ => hw u, fun x => hs h x x.2, fun x => ht h x x.2⟩
  choose Q₀ h1 h2 h3 using fun (v u : B) (h : u < v) => (hX h).exists_isCopyAt hF hr₀ hO
    (fun x hx _ => hCO x hx) (fun x hx => Sum.rec (fun _ => hOw x hx v) fun _ => hOw x hx u) hb
      (hP h) (hPc h)
  have hJ₀ ⦃v z u : B⦄ (h₁ : u < z) (h₂ : z < v) {g : _ → ℝ} (hg : ContDiff ℝ ∞ g)
      (h : (a h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁)
        (isCut_changes h₁ h₂).equiv g) :
      (Y.neck h₁ h₂).IsJoinedAlong L (Q₀ v u (h₁.trans h₂)) (Q₀ v z h₂) (Q₀ z u h₁)
        (isCut_changes h₁ h₂).equiv g :=
    WallPart.Neck.isJoinedAlong_of_isCopyAt (n' := Y.neck h₁ h₂) (hX (h₁.trans h₂)) hF (hw z)
      (S z).isMorse (by linarith) hr hL hL' (fun x hx _ => hCO x hx) (h3 v u _) (h1 v z h₂)
        (h2 v z h₂) (h3 v z h₂) (h1 z u h₁) (h2 z u h₁) (h3 z u h₁) hg h
  have hJ ⦃v z u : B⦄ (h₁ : u < z) (h₂ : z < v) : ∃ g,
      IsFace (changes v.1 z.1) (changes z.1 u.1) id (isCut_changes h₁ h₂).equiv g ∧
        (Y.neck h₁ h₂).IsJoinedAlong L (Q₀ v u (h₁.trans h₂)) (Q₀ v z h₂) (Q₀ z u h₁)
          (isCut_changes h₁ h₂).equiv fun l => g l + d :=
    (hPP h₁ h₂).imp fun g hg => ⟨hg.1, hJ₀ h₁ h₂ (hg.1.contDiff.add contDiff_const) hg.2⟩
  -- the copies are complete
  have key ⦃v u : B⦄ (h : u < v) : (Y.passage h).IsComplete (Q₀ v u h) b :=
    isComplete_of_isJoinedAlong (w := fun v : B => K v) (p := fun v u h => Y.passage h)
      (a := fun v z u h₁ h₂ => Y.neck h₁ h₂) (P := fun v u h => Q₀ v u h) hB hB₁ hM' (by linarith)
        hr hL hL' (fun v u h => h1 v u h) (fun v u h => h2 v u h) (fun v u h x => by
          obtain ⟨j, h5, h6, -, hj⟩ := (hX h).exists_isImage hF hr₀ hO (fun x hx _ => hCO x hx)
            (hP h).mem (h3 v u h)
          exact (h6.isRegularTo_iff (P h).continuous_metric (Q₀ v u h).continuous_metric hj).2
            (hPr h x)) hJ h
  -- the other families do not matter
  classical
  let Q ⦃v u : Fin n → Fin (m + 2)⦄ (h : u < v) :
      Family (Y.passage h).bundle (Times (changes v u)) :=
    if hv : v ∈ B then Q₀ ⟨v, hv⟩ ⟨u, hB h.le hv⟩ h else (Y.passage h).late.family _
  have hQ ⦃v u : Fin n → Fin (m + 2)⦄ (h : u < v) (hv : v ∈ B) :
      Q h = Q₀ ⟨v, hv⟩ ⟨u, hB h.le hv⟩ h := dif_pos hv
  have hS : Y.IsSystem L b B Q := {
    isLowerSet := hB
    le_one := hB₁
    isComplete := fun v u h hv => (hQ h hv).symm ▸ key (v := ⟨v, hv⟩) (u := ⟨u, hB h.le hv⟩) h
    exists_isJoinedAlong := ⟨d, hd, fun v z u h₁ h₂ hv => by
      rw [hQ _ hv, hQ _ hv, hQ _ (hB h₂.le hv)]
      exact hJ (v := ⟨v, hv⟩) (z := ⟨z, hB h₂.le hv⟩) (u := ⟨u, hB (h₁.trans h₂).le hv⟩) h₁ h₂⟩ }
  -- the signs
  obtain ⟨D, _, hD, hD₁⟩ := hF.exists_isBundleMap
  choose e he he' using fun (v u : B) (h : u < v) => (hX h).exists_areCarried hF hr₀ hO
    (fun x hx _ => hCO x hx) (hP h).mem (h3 v u h) (isMorse _ _) (p h).signs (Y.passage h).signs
      (hP h).toIsOver (h1 v u h).toIsOver hD hD₁
  refine ⟨Q, hS, fun v u h => e v u h, fun v u h hP' x y => ?_, fun v z u h₁ h₂ χ hχ => ?_⟩
  · have h4 {Q' : Family (Y.passage h).bundle (Times (changes v.1 u.1))} (hQ' : Q' = Q₀ v u h)
        (h' : Q'.IsOver _ _) : (Y.passage h).signs.number h' univ (limits (fun _ => x) fun _ => y) =
          e v u h * (p h).number hP' x y := by
      subst hQ'
      exact he' v u h univ _
    exact h4 (hQ h v.2) _
  · obtain ⟨g, hg, hg'⟩ := hPP h₁ h₂
    have h4 := hg.contDiff.add (contDiff_const (c := d))
    have h5 ⦃v u : B⦄ (h : u < v) : (P h).IsIn (p h).ends (p h).late (p h).data :=
      ⟨(hP h).toIsOver, fun l => WallPart.dataOff_subset ((hP h).mem l)⟩
    have h6 (x) (hx : x ∈ i.source) (hxC : x ∉ C) : pullImaginary (D x) (U x) = .id ℝ _ ∧
        pullImaginary (valueTurn (G.toFun x * D x)) (U x) = .id ℝ _ := by
      rw [hD₁ x hx hxC, hF.lift_eq hxC, hF.metric_eq_one hxC, one_mul, valueTurn_one,
        pullImaginary_one]
      exact ⟨rfl, rfl⟩
    have h7 := hχ.of_areCarried (m := Y.neck h₁ h₂) hF (hX (h₁.trans h₂)) (hw z) h6
      (by linarith) hr hL hL' (hP _).toIsOver (h5 h₂) (hPc h₂) (h5 h₁) (hPc h₁)
        (h1 v u _).toIsOver (h1 v z h₂) (h2 v z h₂) (h1 z u h₁) (h2 z u h₁) h4 hg'
          (hJ₀ h₁ h₂ h4 hg') (he v u _) (he v z h₂) (he z u h₁)
    simpa only [mul_right_comm _ (e v z h₂)] using h7

end CubeParts

end FurtherProofs.Orbifold

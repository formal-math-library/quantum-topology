/-
The piece above a lift of the meridian of the once-punctured torus.
-/
import Canon.Lemmas.FurtherTheory.TorusTwist.Square
import Canon.Lemmas.Teichmuller.Penner.PantsPieceBasic
import Canon.Lemmas.Teichmuller.Penner.WPAxesGlue
import Mathlib.GroupTheory.Coset.Basic

/-!
# The piece above a lift of the meridian

In a lift of the square the horizontal middle segment lifts the meridian, and its translation
is that of the square.  The piece above it holds the cusp at the upper right corner, is kept by
this translation and by that of the lift of the meridian above it, and only by the group they
generate.

## Main statements

* `FurtherTheory.TorusTwist.exists_piece`: the lift and the piece.
-/

open Topology Filter Set FareySet FareySet.IdealTriangulation Teichmuller.Penner
open scoped Pointwise

noncomputable section

namespace FurtherTheory.TorusTwist

variable {G C E : Type*} [Group G] [MulAction G C] [MulAction G E] [TopologicalSpace E]
  [SimplyConnectedSpace E] [CircularOrder C] {p : E → Surface.puncturedTorus}
  {cusp : C → Filter E} {T : FareySet.IdealTriangulation G p cusp (Fin 3)} {Q : ℝ × ℝ → E}
  {A B : G} {v x y w : C}

/-- A point and a half of the square over it give a class of cosets. -/
def IsClassOf (Q : ℝ × ℝ → E) (B : G) (H : Subgroup G) (e : E) (k : G ⧸ H) : Prop :=
  ∃ g : G, ∃ z ∈ squareDom, g • Q z = e ∧
    ((1 / 2 < z.2 ∧ k = (g : G ⧸ H)) ∨ (z.2 < 1 / 2 ∧ k = ((g * B⁻¹ : G) : G ⧸ H)))

/-- A deck transformation fixing a point is the identity. -/
theorem eq_of_smul_eq (T : FareySet.IdealTriangulation G p cusp (Fin 3)) {g g' : G} {e : E}
    (h : g • e = g' • e) : g = g' := by
  have := T.isQuotientCoveringMap.isCancelSMul
  exact IsCancelSMul.right_cancel _ _ _ h

/-- A point of the punctured torus has a lift in a translate of the square. -/
theorem exists_rep (T : FareySet.IdealTriangulation G p cusp (Fin 3))
    (hQ : IsSquareLift p cusp Q A B v x y w) (e : E) :
    ∃ g : G, ∃ z ∈ squareDom, g • Q z = e := by
  obtain ⟨a, ha, h1⟩ := Surface.IdealTriangulation.exists_circle_exp_two_pi_mul (p e).1.1
  obtain ⟨b, hb, h2⟩ := Surface.IdealTriangulation.exists_circle_exp_two_pi_mul (p e).1.2
  have hz : (a, b) ∈ squareDom := ⟨ha, hb, fun h => (p e).2 <| by
    refine Prod.ext ?_ ?_
    · rw [← h1]; rcases h.1 with rfl | rfl <;> simp
    · rw [← h2]; rcases h.2 with rfl | rfl <;> simp⟩
  obtain ⟨g, hg⟩ := T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    (Subtype.ext ((Prod.ext h1 h2).symm.trans (hQ.proj _ hz).symm) : p e = p (Q (a, b)))
  exact ⟨g, _, hz, hg⟩

/-- **The class is well defined**: the two sides of a seam of two squares give one class. -/
theorem isClassOf_unique (T : FareySet.IdealTriangulation G p cusp (Fin 3))
    (hQ : IsSquareLift p cusp Q A B v x y w) {H : Subgroup G} (hA : A ∈ H)
    (hK : B * A⁻¹ * B⁻¹ ∈ H) {e : E} {k k' : G ⧸ H} (hk : IsClassOf Q B H e k)
    (hk' : IsClassOf Q B H e k') : k = k' := by
  obtain ⟨g, z, hz, he, hcl⟩ := hk
  obtain ⟨g', z', hz', he', hcl'⟩ := hk'
  have hs : squarePoint z = squarePoint z' := by
    rw [← hQ.proj z hz, ← hQ.proj z' hz', ← T.isQuotientCoveringMap.map_smul g,
      ← T.isQuotientCoveringMap.map_smul (e := Q z') g', he, he']
  obtain ⟨c1, c2⟩ := (Prod.mk_inj).1 hs
  rw [Surface.IdealTriangulation.circle_exp_two_pi_mul_eq_iff hz.1 hz'.1] at c1
  rw [Surface.IdealTriangulation.circle_exp_two_pi_mul_eq_iff hz.2.1 hz'.2.1] at c2
  have hmkA : ∀ a : G, ((a * A : G) : G ⧸ H) = a ∧
      ((a * A * B⁻¹ : G) : G ⧸ H) = ((a * B⁻¹ : G) : G ⧸ H) := fun a => by
    refine ⟨QuotientGroup.eq.2 ?_, QuotientGroup.eq.2 ?_⟩
    · simpa [mul_assoc] using H.inv_mem hA
    · simpa [mul_assoc] using hK
  have hside : ∀ {g g' : G} {t : ℝ}, (0, t) ∈ squareDom → g • Q (0, t) = g' • Q (1, t) →
      g = g' * A := fun {g g' t} hm h => by
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hm.2.1.1.lt_of_ne fun e => hm.2.2 ⟨Or.inl rfl, Or.inl e.symm⟩,
      hm.2.1.2.lt_of_ne fun e => hm.2.2 ⟨Or.inl rfl, Or.inr e⟩⟩
    rw [hQ.right t ht, ← mul_smul] at h
    exact eq_of_smul_eq T h
  have hends : ∀ {g g' : G} {s : ℝ}, (s, 0) ∈ squareDom → g • Q (s, 0) = g' • Q (s, 1) →
      g = g' * B := fun {g g' s} hm h => by
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.1.lt_of_ne fun e => hm.2.2 ⟨Or.inl e.symm, Or.inl rfl⟩,
      hm.1.2.lt_of_ne fun e => hm.2.2 ⟨Or.inr e, Or.inl rfl⟩⟩
    rw [hQ.top s hs, ← mul_smul] at h
    exact eq_of_smul_eq T h
  have heq : g • Q z = g' • Q z' := he.trans he'.symm
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := z'
  dsimp only at c1 c2 hcl hcl'
  rcases c1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := eq_of_smul_eq T heq
    rcases hcl with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcl' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | rfl | linarith
  · obtain rfl := hends hz heq
    rcases hcl with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcl' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | linarith | simp
  · obtain rfl := hends hz' heq.symm
    rcases hcl with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcl' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | linarith | simp
  · obtain rfl := hside hz heq
    rcases hcl with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcl' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | exact (hmkA _).1 | exact (hmkA _).2 | linarith
  · exact absurd ⟨Or.inl rfl, Or.inl rfl⟩ hz.2.2
  · exact absurd ⟨Or.inl rfl, Or.inr rfl⟩ hz.2.2
  · obtain rfl := hside hz' heq.symm
    rcases hcl with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcl' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | exact (hmkA _).1.symm | exact (hmkA _).2.symm | linarith
  · exact absurd ⟨Or.inr rfl, Or.inl rfl⟩ hz.2.2
  · exact absurd ⟨Or.inr rfl, Or.inr rfl⟩ hz.2.2

/-- **The class is locally constant** off the lifts of the middle segment. -/
theorem eventually_isClassOf (T : FareySet.IdealTriangulation G p cusp (Fin 3))
    (hQ : IsSquareLift p cusp Q A B v x y w) {H : Subgroup G} (hA : A ∈ H)
    (hK : B * A⁻¹ * B⁻¹ ∈ H) {e : E} {k : G ⧸ H} (hk : IsClassOf Q B H e k) :
    ∀ᶠ e' in 𝓝 e, IsClassOf Q B H e' k := by
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  choose g z hz hgz using exists_rep T hQ
  obtain ⟨U, hU, hdisj⟩ := hp.disjoint e
  by_contra hcon
  have := frequently_iff_neBot.1 (not_eventually.1 hcon)
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (𝓝 e ⊓ 𝓟 {e' | ¬ IsClassOf Q B H e' k})
  have hue : (u : Filter E) ≤ 𝓝 e := hu.trans inf_le_left
  have hnot : ∀ᶠ e' in (u : Filter E), ¬ IsClassOf Q B H e' k :=
    (hu.trans inf_le_right) (mem_principal_self _)
  obtain ⟨z₀, hz₀, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_Icc
    |>.ultrafilter_le_nhds (u.map z) (le_principal_iff.2
      (show ∀ᶠ e' in (u : Filter E), z e' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
        Eventually.of_forall fun e' => ⟨(hz e').1, (hz e').2.1⟩))
  have hzlim : Tendsto z u (𝓝 z₀) := hlim
  have hsq : squarePoint z₀ = (p e : Circle × Circle) := by
    refine tendsto_nhds_unique ((?_ : Continuous squarePoint).continuousAt.tendsto.comp hzlim)
      ((continuous_subtype_val.comp hp.toIsQuotientMap.continuous).continuousAt.tendsto.comp hue
        |>.congr fun e' => ?_)
    · unfold squarePoint; fun_prop
    · show (p e' : Circle × Circle) = squarePoint (z e')
      rw [← hQ.proj _ (hz e'), ← hp.map_smul (e := Q (z e')) (g e'), hgz]
  have hmem : z₀ ∈ squareDom := ⟨hz₀.1, hz₀.2, fun h => (p e).2 <| by
    rw [← hsq]
    rcases h with ⟨h1 | h1, h2 | h2⟩ <;> exact Prod.ext (by simp [squarePoint, h1])
      (by simp [squarePoint, h2])⟩
  obtain ⟨g₀, hg₀⟩ := hp.apply_eq_iff_mem_orbit.1
    (Subtype.ext (hsq.symm.trans (hQ.proj _ hmem).symm) : p e = p (Q z₀))
  dsimp only at hg₀
  have hnear : Tendsto (fun e' => g₀ • Q (z e')) u (𝓝 e) := by
    rw [← hg₀]
    exact (continuous_const_smul g₀).continuousAt.tendsto.comp
      ((hQ.continuousOn z₀ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hzlim, Eventually.of_forall hz⟩))
  obtain ⟨g₁, z₁, hz₁, he₁, hcl⟩ := id hk
  have hfree : z₀.2 ≠ 1 / 2 := by
    intro h
    have h2 : Circle.exp (2 * Real.pi * z₁.2) = Circle.exp (2 * Real.pi * (1 / 2)) := by
      have := congrArg Prod.snd hsq
      rw [← h]
      refine Eq.trans ?_ this.symm
      rw [← he₁, hp.map_smul, hQ.proj _ hz₁]
      rfl
    rcases (Surface.IdealTriangulation.circle_exp_two_pi_mul_eq_iff hz₁.2.1
      (by norm_num)).1 h2 with e | ⟨-, e⟩ | ⟨-, e⟩
    · rcases hcl with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    · norm_num at e
    · norm_num at e
  obtain ⟨k₀, hk₀, hev⟩ : ∃ k₀, IsClassOf Q B H e k₀ ∧ ∀ᶠ e' in (u : Filter E),
      g e' = g₀ → IsClassOf Q B H e' k₀ := by
    rcases hfree.lt_or_gt with h | h
    · exact ⟨_, ⟨g₀, z₀, hmem, hg₀, Or.inr ⟨h, rfl⟩⟩,
        ((continuous_snd.continuousAt.tendsto.comp hzlim).eventually (gt_mem_nhds h)).mono
          fun e' h' hg => ⟨g e', z e', hz e', hgz e', Or.inr ⟨h', by rw [hg]⟩⟩⟩
    · exact ⟨_, ⟨g₀, z₀, hmem, hg₀, Or.inl ⟨h, rfl⟩⟩,
        ((continuous_snd.continuousAt.tendsto.comp hzlim).eventually (lt_mem_nhds h)).mono
          fun e' h' hg => ⟨g e', z e', hz e', hgz e', Or.inl ⟨h', by rw [hg]⟩⟩⟩
  obtain rfl := isClassOf_unique T hQ hA hK hk hk₀
  obtain ⟨e', h1, h2, h3, h4⟩ :=
    ((hnear.eventually_mem hU).and
      ((Filter.Eventually.filter_mono hue hU).and (hev.and hnot))).exists
  refine h4 (h3 (eq_comm.1 (mul_inv_eq_one.1 (hdisj _ ⟨g₀ • Q (z e'), ⟨e', h2, ?_⟩, h1⟩))))
  show (g₀ * (g e')⁻¹) • e' = g₀ • Q (z e')
  rw [mul_smul, show (g e')⁻¹ • e' = Q (z e') from inv_smul_eq_iff.2 (hgz e').symm]

variable [LocallyConnectedSpace E] {c : Unit → C(Circle, Surface.puncturedTorus)}

/-- **The lift of the meridian and the piece above it.** -/
theorem exists_piece (T : FareySet.IdealTriangulation G p cusp (Fin 3))
    (hQ : IsSquareLift p cusp Q A B v x y w)
    (hmer : ∀ z, (c () z : Circle × Circle) = (z, Circle.exp Real.pi)) :
    ∃ (l : C(ℝ, E)) (R : Set E),
      (∀ s : ℝ, p (l s) = c () (Circle.exp (2 * Real.pi * s))) ∧ l 0 = Q (0, 1 / 2) ∧
      A • l 0 = l 1 ∧ IsPiece p c R ∧ (fun e => A • e) '' R = R ∧
      (fun e => (B * A⁻¹ * B⁻¹) • e) '' R = R ∧
      (∀ a : G, ∀ e ∈ R, a • e ∈ R → a ∈ Subgroup.closure {A, B * A⁻¹ * B⁻¹}) ∧
      range l ⊆ frontier R ∧ (fun e => B • e) '' range l ⊆ frontier R ∧ R ∈ cusp y := by
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  set H := Subgroup.closure {A, B * A⁻¹ * B⁻¹}
  have hA : A ∈ H := Subgroup.subset_closure (by simp)
  have hK : B * A⁻¹ * B⁻¹ ∈ H := Subgroup.subset_closure (by simp)
  -- off the meridian
  set free : Set E := {e | p e ∉ ⋃ i, range (c i)}
  have hcl : IsClosed (⋃ i, range (c i)) :=
    (isCompact_iUnion fun i => isCompact_range (c i).continuous).isClosed
  have hfo : IsOpen free := hcl.isOpen_compl.preimage hp.toIsQuotientMap.continuous
  have hfree : ∀ {z : ℝ × ℝ}, z ∈ squareDom → z.2 ≠ 1 / 2 → ∀ g : G, g • Q z ∈ free := by
    intro z hz hne g hmem
    obtain ⟨_, ⟨s, hs⟩⟩ := mem_iUnion.1 hmem
    have h := congrArg (fun q : Surface.puncturedTorus => (q : Circle × Circle).2) hs
    simp only [hmer, hp.map_smul, hQ.proj z hz, squarePoint] at h
    rcases (Surface.IdealTriangulation.circle_exp_two_pi_mul_eq_iff (a := 1 / 2)
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hz.2.1).1
      ((congrArg Circle.exp (show 2 * Real.pi * (1 / 2) = Real.pi by ring)).trans h)
      with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact hne e.symm
    all_goals norm_num at e
  have hpi : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  -- the lift of the meridian
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 1 / 2) : ℝ × ℝ) ∈ squareDom := fun s hs =>
    ⟨hs, by norm_num, fun h => by rcases h.2 with e | e <;> norm_num at e⟩
  have hover : ∀ s ∈ Icc (0 : ℝ) 1,
      p (Q (s, 1 / 2)) = c () (Circle.exp (2 * Real.pi * s)) := fun s hs => by
    refine Subtype.ext ?_
    rw [hQ.proj _ (hmid s hs), hmer]
    simp [squarePoint, hpi, -one_div]
  obtain ⟨l, hl', hl1, hlQ⟩ := exists_meridian_lift T hQ hmer
  -- the piece
  set e₀ : E := Q (1 / 2, 1)
  have hd₀ : ((1 / 2, 1) : ℝ × ℝ) ∈ squareDom :=
    ⟨by norm_num, by norm_num, fun h => by rcases h.1 with e | e <;> norm_num at e⟩
  have he₀ : e₀ ∈ free := one_smul G e₀ ▸ hfree hd₀ (by norm_num) 1
  set R := connectedComponentIn free e₀
  have hR : IsPiece p c R := by
    refine ⟨hfo.connectedComponentIn, isPreconnected_connectedComponentIn,
      ⟨e₀, mem_connectedComponentIn he₀⟩, fun e he => connectedComponentIn_subset _ _ he,
      fun e he => by_contra fun hn => ?_⟩
    obtain ⟨e', h1, h2⟩ := mem_closure_iff.1 he.1 _ hfo.connectedComponentIn
      (mem_connectedComponentIn (F := free) hn)
    refine he.2 (hfo.connectedComponentIn.interior_eq.symm ▸ ?_)
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hn
  have hseg : ∀ {S : Set (ℝ × ℝ)}, IsPreconnected S → S ⊆ squareDom → (∀ z ∈ S, z.2 ≠ 1 / 2) →
      ∀ g : G, (∃ z ∈ S, g • Q z ∈ R) → (fun z => g • Q z) '' S ⊆ R := by
    rintro S hS hsub hne g ⟨z, hzS, hzR⟩
    have hc' : IsPreconnected ((fun z => g • Q z) '' S) :=
      hS.image _ ((continuous_const_smul g).comp_continuousOn (hQ.continuousOn.mono hsub))
    rw [show R = connectedComponentIn free (g • Q z) from connectedComponentIn_eq hzR]
    exact hc'.subset_connectedComponentIn ⟨z, hzS, rfl⟩
      (by rintro _ ⟨z', h, rfl⟩; exact hfree (hsub h) (hne z' h) g)
  -- upper half and lower half above it
  set up : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioc (1 / 2) 1
  set down : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ico 0 (1 / 2)
  have hupR : (fun z => (1 : G) • Q z) '' up ⊆ R :=
    hseg (isPreconnected_Ioo.prod isPreconnected_Ioc) (fun z hz => ⟨Ioo_subset_Icc_self hz.1,
      ⟨by linarith [hz.2.1], hz.2.2⟩, fun h => h.1.elim (fun e => hz.1.1.ne' e) fun e =>
        hz.1.2.ne e⟩) (fun z hz => hz.2.1.ne') 1
      ⟨(1 / 2, 1), by norm_num [up], by rw [one_smul]; exact mem_connectedComponentIn he₀⟩
  simp only [one_smul] at hupR
  have hdownR : (fun z => B • Q z) '' down ⊆ R :=
    hseg (isPreconnected_Ioo.prod isPreconnected_Ico) (fun z hz => ⟨Ioo_subset_Icc_self hz.1,
      ⟨hz.2.1, by linarith [hz.2.2]⟩, fun h => h.1.elim (fun e => hz.1.1.ne' e) fun e =>
        hz.1.2.ne e⟩) (fun z hz => hz.2.2.ne) B
      ⟨(1 / 2, 0), by norm_num [down], by
        rw [← hQ.top _ (by norm_num)]; exact mem_connectedComponentIn he₀⟩
  -- the translations keep it
  have hkeep : ∀ (a : G), ∀ e ∈ R, a • e ∈ R → (fun e => a • e) '' R = R := by
    intro a e he hae
    have him : (fun e => a • e) '' R = connectedComponentIn free (a • e) := by
      have hpre : ∀ (b : G) (e' : E), b • e' ∈ free ↔ e' ∈ free := fun b e' => by
        simp [free, hp.map_smul]
      rw [show R = connectedComponentIn free e from connectedComponentIn_eq he]
      rw [show (fun e' => a • e') = Homeomorph.smul a from rfl,
        (Homeomorph.smul a).image_connectedComponentIn (connectedComponentIn_subset _ _ he)]
      congr 1
      ext e'
      refine ⟨?_, fun h => ⟨a⁻¹ • e', (hpre _ _).2 h, smul_inv_smul a e'⟩⟩
      rintro ⟨e'', h, rfl⟩
      exact (hpre _ _).2 h
    rw [him, ← connectedComponentIn_eq hae]
  have hcross : ∀ (g : G) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → t ≠ 0 → t ≠ 1 → t ≠ 1 / 2 →
      (g • Q (0, t) ∈ R ↔ g • Q (1 / 2, t) ∈ R) ∧ (g • Q (1, t) ∈ R ↔ g • Q (1 / 2, t) ∈ R) := by
    intro g t ht h0 h1 h2
    have hsub : Icc (0 : ℝ) 1 ×ˢ {t} ⊆ squareDom := by
      rintro ⟨a, b⟩ ⟨ha, rfl⟩
      exact ⟨ha, ht, fun h => h.2.elim h0 h1⟩
    have key := fun z hz => hseg (isPreconnected_Icc.prod isPreconnected_singleton) hsub
      (fun z hz => by rw [mem_singleton_iff.1 hz.2]; exact h2) g ⟨z, hz⟩
    have m : ∀ a ∈ Icc (0 : ℝ) 1, (a, t) ∈ Icc (0 : ℝ) 1 ×ˢ ({t} : Set ℝ) := fun a ha => ⟨ha, rfl⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    exacts [key _ ⟨m 0 (by simp), h⟩ ⟨_, m _ (by norm_num), rfl⟩,
      key _ ⟨m _ (by norm_num), h⟩ ⟨_, m 0 (by simp), rfl⟩,
      key _ ⟨m 1 (by simp), h⟩ ⟨_, m _ (by norm_num), rfl⟩,
      key _ ⟨m _ (by norm_num), h⟩ ⟨_, m 1 (by simp), rfl⟩]
  have hAR : (fun e => A • e) '' R = R := by
    have h : (1 : G) • Q (1 / 2, 3 / 4) ∈ R := by
      rw [one_smul]; exact hupR ⟨_, by norm_num [up], rfl⟩
    obtain ⟨c0, c1⟩ := hcross 1 (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hkeep A _ (c0.2 h) ?_
    rw [one_smul, ← hQ.right _ (by norm_num)]
    simpa using c1.2 h
  have hKR : (fun e => (B * A⁻¹ * B⁻¹) • e) '' R = R := by
    have h : B • Q (1 / 2, 1 / 4) ∈ R := hdownR ⟨_, by norm_num [down], rfl⟩
    obtain ⟨c0, c1⟩ := hcross B (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hkeep _ _ (c1.2 h) ?_
    rw [hQ.right _ (by norm_num), ← mul_smul, ← mul_smul,
      show B * A⁻¹ * B⁻¹ * B * A = B by group]
    exact c0.2 h
  -- the class on it
  have hclass : ∀ e ∈ R, IsClassOf Q B H e ((1 : G) : G ⧸ H) := by
    set V : Set E := {e | IsClassOf Q B H e ((1 : G) : G ⧸ H)}
    set W : Set E := {e | ∃ k, k ≠ ((1 : G) : G ⧸ H) ∧ IsClassOf Q B H e k}
    refine IsPreconnected.subset_left_of_subset_union (u := V) (v := W)
      (isOpen_iff_mem_nhds.2 fun e he => eventually_isClassOf T hQ hA hK he)
      (isOpen_iff_mem_nhds.2 fun e ⟨k, hk, he⟩ =>
        (eventually_isClassOf T hQ hA hK he).mono fun e' h => ⟨k, hk, h⟩)
      (disjoint_left.2 fun e h ⟨k, hk, h'⟩ => hk (isClassOf_unique T hQ hA hK h' h)) ?_
      ⟨e₀, mem_connectedComponentIn he₀, 1, (1 / 2, 1), hd₀, by simp [e₀],
        Or.inl ⟨by norm_num, rfl⟩⟩ isPreconnected_connectedComponentIn
    intro e he
    obtain ⟨g, z, hz, rfl⟩ := exists_rep T hQ e
    have hne : z.2 ≠ 1 / 2 := fun h => hR.free _ he <| mem_iUnion.2 ⟨(), Circle.exp (2 * Real.pi *
      z.1), Subtype.ext (by
        rw [hp.map_smul, hQ.proj z hz, hmer]
        simp [squarePoint, h, hpi, -one_div])⟩
    obtain ⟨k, hk⟩ : ∃ k, IsClassOf Q B H (g • Q z) k := hne.lt_or_gt.elim
      (fun h => ⟨_, g, z, hz, rfl, Or.inr ⟨h, rfl⟩⟩) fun h => ⟨_, g, z, hz, rfl, Or.inl ⟨h, rfl⟩⟩
    by_cases h : k = ((1 : G) : G ⧸ H)
    · subst h
      exact Or.inl hk
    · exact Or.inr ⟨k, h, hk⟩
  have hstab : ∀ a : G, ∀ e ∈ R, a • e ∈ R → a ∈ H := by
    intro a e he hae
    obtain ⟨g, z, hz, hge, hcl'⟩ := hclass e he
    have h' : IsClassOf Q B H (a • e) ((a : G) : G ⧸ H) := by
      refine ⟨a * g, z, hz, by rw [mul_smul, hge], hcl'.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩⟩
      · have := QuotientGroup.eq.1 h.2
        exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
      · have := QuotientGroup.eq.1 h.2
        exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
    have := QuotientGroup.eq.1 (isClassOf_unique T hQ hA hK h' (hclass _ hae))
    simpa using inv_mem this
  -- the boundary
  have hbd : ∀ {e : E}, e ∈ frontier R → ∀ n : ℤ, A ^ n • e ∈ frontier R := by
    intro e he n
    have hn : (fun e => (A ^ n) • e) '' R = R := by
      have hmem : A ∈ MulAction.stabilizer G R := by simpa [← image_smul] using hAR
      simpa [← image_smul] using Subgroup.zpow_mem _ hmem n
    rw [← hn, show (fun e => A ^ n • e) = Homeomorph.smul (A ^ n) from rfl,
      ← Homeomorph.image_frontier]
    exact mem_image_of_mem _ he
  have hbd' : ∀ {e : E}, e ∈ frontier R → ∀ n : ℤ,
      (B * A * B⁻¹) ^ n • e ∈ frontier R := by
    intro e he n
    have hn : (fun e => ((B * A * B⁻¹) ^ n) • e) '' R = R := by
      have hmem : B * A⁻¹ * B⁻¹ ∈ MulAction.stabilizer G R := by simpa [← image_smul] using hKR
      have := Subgroup.zpow_mem _ (inv_mem hmem) n
      rw [show (B * A⁻¹ * B⁻¹)⁻¹ = B * A * B⁻¹ by group] at this
      simpa [← image_smul] using this
    rw [← hn, show (fun e => (B * A * B⁻¹) ^ n • e) = Homeomorph.smul ((B * A * B⁻¹) ^ n) from rfl,
      ← Homeomorph.image_frontier]
    exact mem_image_of_mem _ he
  have hline : ∀ s : ℝ, l s = A ^ ⌊s⌋ • Q (Int.fract s, 1 / 2) := fun s => by
    have e : Q (Int.fract s, 1 / 2) = l (Int.fract s) :=
      (hlQ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩).symm
    rw [e]
    have := lift_add_intCast T hl' hl1 ⌊s⌋ (Int.fract s)
    rwa [Int.fract_add_floor] at this
  have hmem_front : ∀ (g : G) (I : Set ℝ), 1 / 2 ∈ closure I →
      (∀ a ∈ Ioo (0 : ℝ) 1, ∀ t ∈ I, (a, t) ∈ squareDom ∧ g • Q (a, t) ∈ R) →
      ∀ a ∈ Icc (0 : ℝ) 1, g • Q (a, 1 / 2) ∈ frontier R := by
    intro g I hI hIR a ha
    refine ⟨?_, fun hi => hR.free _ (interior_subset hi) (mem_iUnion.2 ⟨(), _,
      (hover a ha).symm.trans (hp.map_smul g).symm⟩)⟩
    have hcl : (a, 1 / 2) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ I) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one]
      exact ⟨ha, hI⟩
    have hct := ((continuous_const_smul g).comp_continuousOn hQ.continuousOn) _ (hmid a ha)
    exact closure_mono (by rintro _ ⟨⟨a', t⟩, h, rfl⟩; exact (hIR a' h.1 t h.2).2)
      ((hct.mono fun z hz => (hIR z.1 hz.1 z.2 hz.2).1).mem_closure_image hcl)
  have hfr1 : ∀ a ∈ Icc (0 : ℝ) 1, (1 : G) • Q (a, 1 / 2) ∈ frontier R :=
    hmem_front 1 (Ioo (1 / 2) 1) (by rw [closure_Ioo (by norm_num)]; norm_num) fun a ha t ht =>
      ⟨⟨Ioo_subset_Icc_self ha, ⟨by linarith [ht.1], ht.2.le⟩,
        fun h => h.1.elim (fun e => ha.1.ne' e) fun e => ha.2.ne e⟩,
        by rw [one_smul]; exact hupR ⟨(a, t), ⟨ha, Ioo_subset_Ioc_self ht⟩, rfl⟩⟩
  have hfrB : ∀ a ∈ Icc (0 : ℝ) 1, B • Q (a, 1 / 2) ∈ frontier R :=
    hmem_front B (Ioo 0 (1 / 2)) (by rw [closure_Ioo (by norm_num)]; norm_num) fun a ha t ht =>
      ⟨⟨Ioo_subset_Icc_self ha, ⟨ht.1.le, by linarith [ht.2]⟩,
        fun h => h.1.elim (fun e => ha.1.ne' e) fun e => ha.2.ne e⟩,
        hdownR ⟨(a, t), ⟨ha, Ioo_subset_Ico_self ht⟩, rfl⟩⟩
  refine ⟨l, R, hl', hlQ (left_mem_Icc.2 zero_le_one), hl1, hR, hAR, hKR, hstab, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    rw [hline]
    exact hbd (by simpa using hfr1 _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩) _
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    show B • l s ∈ _
    rw [hline, ← mul_smul,
      show B * A ^ ⌊s⌋ = (B * A * B⁻¹) ^ ⌊s⌋ * B by rw [conj_zpow]; group, mul_smul]
    exact hbd' (hfrB _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩) _
  · have hmem : free ∈ cusp y := by
      filter_upwards [T.tendsto_cusp y
        ((isCompact_iUnion fun i => isCompact_range (c i).continuous).compl_mem_cocompact)]
        with e he using he
    obtain ⟨P, hP, hPf, hPc⟩ := T.exists_isPreconnected_cusp y free hmem
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨s, hs, hsP⟩ := (hev.and (hQ.tendsto_top.eventually_mem hP)).exists
    refine mem_of_superset hP ?_
    rw [show R = connectedComponentIn free (Q (s, 1)) from connectedComponentIn_eq
      (hupR ⟨(s, 1), ⟨hs, by norm_num⟩, rfl⟩)]
    exact hPc.subset_connectedComponentIn hsP hPf

end FurtherTheory.TorusTwist

end

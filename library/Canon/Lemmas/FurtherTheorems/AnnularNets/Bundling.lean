import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.BandSplit
import Canon.Lemmas.FurtherTheorems.AnnularNets.Bar
import Canon.Lemmas.FurtherTheorems.AnnularNets.Class

/-!
# Nets with one strand across a radius

Before all boundary points the strands of a net across a radius can be bundled into one. So every
net has the class of a net with one strand between two angles there.

## Main results

* `FurtherTheorems.AnnularNets.NetHom.mk_eq`: nets with one value in a disc and one outside it.
* `FurtherTheorems.AnnularNets.Net.exists_bar`: the bundling.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W : CirclePoints C} {a b : ℝ}

/-- The points of a net outside a compact part of the open annulus are on the radii of its boundary
points. -/
theorem Net.exists_radius (G : Net V W) : ∃ ε > (0 : ℝ), ∀ x y : ℝ, y ∉ Icc ε (1 - ε) →
    proj ⟨x, y⟩ ∈ G.support → ∃ p ∈ V.points ++ W.points, ∃ m : ℤ, x = p.1 + m := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  refine ⟨ε, hε, fun x y hy hxy => ?_⟩
  obtain ⟨p, hp, τ, -, he⟩ := exists_of_mem_support_segments
    (mem_support_of_occursOutside G.toColouredGraph (isClosed_Icc.preimage continuous_snd) ha.1 hxy
      hy)
  obtain ⟨⟨m, hm⟩, -⟩ := proj_eq_iff.1 he
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp <;>
    refine ⟨q, by simp [hq], -m, ?_⟩ <;> simp [AffineMap.lineMap_apply] at hm <;> push_cast <;>
      linarith

variable [PivotalCategoryB C]

/-- Null combinations of a disc in the open annulus. -/
theorem NetHom.sum_smul_mk_eq_zero (k : Type w) [Field k] [Linear k C] {n : ℕ} (q : Fin n → k)
    (G : Fin n → Net V W) {h : ℂ → Cylinder}
    (hd : IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1} h) {L : List (Leg C)}
    {y : Fin n → (𝟙_ C ⟶ legsObj L)} (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, q i • y i = 0) : ∑ i, q i • NetHom.mk k (G i) = 0 := by
  have e : ∑ i, q i • NetHom.mk k (G i) =
      Submodule.Quotient.mk (∑ i, Finsupp.single (G i) (q i)) := by
    simp [NetHom.mk, ← Submodule.mkQ_apply, ← map_smul, ← map_sum]
  rw [e]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨n, q, G, L, h, y, hd, hy, ha, h0, rfl⟩)

/-- Nets with one value in a disc in the open annulus that agree outside it have one class. -/
theorem NetHom.mk_eq (k : Type w) [Field k] [Linear k C] (G G' : Net V W) {h : ℂ → Cylinder}
    (hd : IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1} h) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c)
    (hv' : HasValue G'.toGraphData h unitSquare L c)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) : NetHom.mk k G = NetHom.mk k G' := by
  have := NetHom.sum_smul_mk_eq_zero k ![1, -1] ![G, G'] hd (y := ![c, c])
    (fun i => by fin_cases i <;> assumption) (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [agreeOutside_self G.toColouredGraph _, ha, ⟨ha.2, ha.1⟩,
        agreeOutside_self G'.toColouredGraph _]) (by simp)
  simpa [← sub_eq_add_neg, sub_eq_zero] using this

/-- **One strand across a radius.** Every net has the class of one that crosses the radii in a part
of the annulus before all boundary points in one strand. -/
theorem Net.exists_bar (k : Type w) [Field k] [Linear k C] (hC : IsUnitCentral C) (G : Net V W)
    {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α < β) (hβ : IsBase V W β) : ∃ B : Set ℝ, B.Finite ∧
      ∀ a b, a ∉ B → b ∉ B → α < a → a < b → b < β → ∃ (X : C) (G' : Net V W),
        NetHom.mk k G' = NetHom.mk k G ∧
          IsBar G'.toGraphData (a + (b - a) * (3 / 10)) (a + (b - a) * (2 / 5)) X := by
  have hβ1 := hβ.lt_one
  obtain ⟨ε₁, hε₁, hheight⟩ := G.exists_heights hC
  obtain ⟨ε₂, hε₂, hrad⟩ := G.exists_radius
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min (lt_min hε₁ hε₂) one_half_pos)
  obtain ⟨hδ12, hδ2⟩ := lt_min_iff.1 hδ
  obtain ⟨hδ1, hδ2'⟩ := lt_min_iff.1 hδ12
  obtain ⟨B, hB, hcol⟩ := G.exists_column hαβ (by linarith)
  refine ⟨B, hB, fun a b ha hb hαa hab hbβ => ?_⟩
  have ha0 : 0 < a := by linarith
  have hb1 : b < a + 1 := by linarith
  have hba : 0 < b - a := by linarith
  have hδδ : 0 < 1 - 2 * δ := by linarith
  have hV : IsPart V.points a b [] := isPart_nil ha0 fun x hx => hbβ.trans (hβ.top x hx)
  have hW : IsPart W.points a b [] := isPart_nil ha0 fun x hx => hbβ.trans (hβ.bottom x hx)
  obtain ⟨r, l, c, H⟩ := hcol a b ha hb hαa hab hbβ hV hW
  have H' := (hheight hab hb1 hV hW ⟨by norm_num, hε₁⟩ ⟨by linarith, by norm_num⟩
    (show δ ∈ Ioo (-1) ε₁ from ⟨by linarith, hδ1⟩)
    (show 1 - δ ∈ Ioo (1 - ε₁) 2 from ⟨by linarith, by linarith⟩) H).unquarter.unquarter.unquarter
  have hd : IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1}
      (((patch a b δ (1 - δ) ∘ quarterTurn) ∘ quarterTurn) ∘ quarterTurn) :=
    isEmbeddedDisc_quarterTurn (isEmbeddedDisc_quarterTurn (isEmbeddedDisc_quarterTurn
      (isEmbeddedDisc_patch hab hb1 (by linarith) fun _ _ y hy =>
        ⟨show 0 < y by linarith [hy.1], show y < 1 by linarith [hy.2]⟩)))
  have hh : ∀ z, (((patch a b δ (1 - δ) ∘ quarterTurn) ∘ quarterTurn) ∘ quarterTurn) z =
      proj ⟨a + (b - a) * z.im, 1 - δ - (1 - 2 * δ) * z.re⟩ := fun z => by
    change patch a b δ (1 - δ) (quarterTurn (quarterTurn (quarterTurn z))) = _
    rw [patch_apply, quarterTurn_apply, quarterTurn_apply, quarterTurn_apply]
    congr 1
    apply Complex.ext <;> simp
    ring
  set h := ((patch a b δ (1 - δ) ∘ quarterTurn) ∘ quarterTurn) ∘ quarterTurn
  obtain ⟨Lb, Lr, Lt, Ll, hS, _, er, _, el, hv⟩ := H'
  obtain rfl : Lr = [] := List.map_eq_nil_iff.1 er
  obtain rfl : Ll = [] := List.map_eq_nil_iff.1 el
  obtain ⟨c', hv⟩ : ∃ c', HasValue G.toGraphData h unitSquare (Lb ++ Lt) c' := by
    have e : Lb ++ ([] ++ (Lt ++ [])) = Lb ++ Lt := by simp
    exact e ▸ ⟨_, hv⟩
  obtain ⟨G', hG', hsplit, hv'⟩ :=
    exists_splitBand G.toColouredGraph (hd.mono (subset_univ _)) hS hv
  have hK := isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)
  obtain ⟨N, rfl⟩ := G.exists_of_agreeOutside G' hK (by rintro _ ⟨z, hz, rfl⟩; exact hd.mapsTo hz)
    ⟨hG'.2, hG'.1⟩
  -- the points between the radii
  have hmid : ∀ x ∈ Icc (a + (b - a) * (3 / 10)) (a + (b - a) * (2 / 5)), ∀ y,
      proj ⟨x, y⟩ ∈ N.support → y = 1 / 2 ∧ proj ⟨x, y⟩ ∉ range N.vertex := by
    intro x hx y hxy
    have hxa : a < x := by linarith [hx.1]
    have hxb : x < b := by linarith [hx.2]
    by_cases hy : y ∈ Icc δ (1 - δ)
    · have hw : (⟨(1 - δ - y) / (1 - 2 * δ), (x - a) / (b - a)⟩ : ℂ) ∈ unitSquare :=
        ⟨⟨div_nonneg (by linarith [hy.2]) hδδ.le, (div_le_one hδδ).2 (by linarith [hy.1])⟩,
          div_nonneg (by linarith) hba.le, (div_le_one hba).2 (by linarith)⟩
      have e : h ⟨(1 - δ - y) / (1 - 2 * δ), (x - a) / (b - a)⟩ = proj ⟨x, y⟩ := by
        rw [hh]
        congr 1
        apply Complex.ext <;> simp only
        · rw [mul_div_cancel₀ _ hba.ne']
          ring
        · rw [mul_div_cancel₀ _ hδδ.ne']
          ring
      obtain ⟨h1, h2⟩ := hsplit.middle hd.injOn hw
        (by rw [lt_div_iff₀ hba]; linarith [hx.1]) (by rw [div_lt_iff₀ hba]; linarith [hx.2])
      rw [e] at h1 h2
      refine ⟨?_, h1⟩
      have := h2 hxy
      rw [div_eq_iff hδδ.ne'] at this
      linarith
    · exfalso
      obtain ⟨p, hp, m, rfl⟩ := hrad x y (fun h' => hy ⟨by linarith [h'.1], by linarith [h'.2]⟩)
        (mem_support_of_occursOutside N.toColouredGraph hK.isClosed hG'.2 hxy fun ⟨z, hz, e⟩ =>
          hy (by
            rw [hh] at e
            have e' := (proj_eq_iff.1 e).2
            simp only at e'
            rw [← e']
            exact ⟨by nlinarith [hz.1.2], by nlinarith [hz.1.1]⟩))
      have hp' : β < p.1 ∧ p.1 < 1 := (List.mem_append.1 hp).elim
        (fun h => ⟨hβ.top p h, (V.mem p h).2⟩) fun h => ⟨hβ.bottom p h, (W.mem p h).2⟩
      have h1 : (-1 : ℝ) < m := by linarith
      have h2 : (m : ℝ) < 0 := by linarith
      norm_cast at h1 h2
      omega
  obtain ⟨e, ψ, hA, pm, pc, pI, pg⟩ := hsplit.strand_lower
  have hI : MapsTo (fun u : ℝ => 1 / 5 + 2 / 5 * u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨_, N, (NetHom.mk_eq k G N hd hv hv' hG').symm, ⟨e, _, hA,
    pm.comp (fun u _ v _ huv => by simpa using huv) hI, pc.comp (by fun_prop) hI, pI.comp hI,
    fun u hu => (pg _ (hI hu)).trans ?_⟩, fun x hx y hxy => (hmid x hx y hxy).1,
    fun x hx y v hv => (hmid x hx y (.inl ⟨v, hv⟩)).2 ⟨v, hv⟩⟩
  rw [hh]
  congr 1
  apply Complex.ext <;> simp <;> ring

end FurtherTheorems.AnnularNets

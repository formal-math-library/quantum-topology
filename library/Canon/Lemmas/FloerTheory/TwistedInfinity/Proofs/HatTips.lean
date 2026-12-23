/-
Lemmas only: the signed hat complexes at the high tips of a wound circle are exact.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.HatTips
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.SignedHat
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Windings
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Signed hat complexes at the tips

At the tips next to the last of a circle wound many times the degrees of a torsion generator over
itself are not all zero and large.  So the hat complexes there are exact over the integers, for
every system of orientations (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Section 10).

## Main results

* `FloerTheory.TwistedInfinity.isExact_of_subsingleton_hat`: no homology, an exact matrix.
* `FloerTheory.TwistedInfinity.exists_signedHatVanishing`: the bound for the windings.
* `FloerTheory.TwistedInfinity.exists_hatTips`: the tips.
-/

open scoped Manifold ContDiff Matrix
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.Weighted (weight)

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- **No hat homology, an exact matrix.** -/
theorem isExact_of_subsingleton_hat {R G : Type*} [CommRing R] [Fintype G] {c : G → G → ℤ → R}
    (h : Subsingleton (levelHomology c Flavour.hat.levels)) :
    IsExact (Matrix.of fun y x => c x y 0) := by
  classical
  have : Unique Flavour.hat.levels := ⟨⟨⟨0, rfl⟩⟩, fun i => Subtype.ext i.2⟩
  have hs : FlavourLevels.IsSummable c Flavour.hat.levels := fun x y i _ =>
    (finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  have hU : lowerLevel R G Flavour.hat.levels = 0 := Finsupp.lhom_ext fun p r => by
    have hp : (p.2 : ℤ) - 1 ∉ Flavour.hat.levels := fun h => by
      have h0 : (p.2 : ℤ) = 0 := p.2.2
      have h1 : (p.2 : ℤ) - 1 = 0 := h
      omega
    simp [lowerLevel, hp]
  have hcomm : Commute (lowerLevel R G Flavour.hat.levels)
      (levelDifferential c Flavour.hat.levels) := hU ▸ Commute.zero_left _
  have happ (v : G × Flavour.hat.levels →₀ R) (y : G) :
      levelDifferential c Flavour.hat.levels v (y, default) =
        (Matrix.of (fun y x => c x y 0) *ᵥ fun x => v (x, default)) y := by
    refine (FlavourLevels.levelMap_apply hs v y default).trans ?_
    rw [Finsupp.sum_fintype _ _ fun p => zero_mul _, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_unique, sub_self, mul_comm]
    rfl
  intro z hz
  let V : G × Flavour.hat.levels →₀ R := Finsupp.equivFunOnFinite.symm fun p => z p.1
  have hV : levelDifferential c Flavour.hat.levels V = 0 := Finsupp.ext fun ⟨y, i⟩ => by
    rw [Unique.eq_default i]
    exact (happ V y).trans (congrFun hz y)
  obtain ⟨W, hW⟩ := (HeegaardFloer.PolynomialHomology.cycleClass_eq_zero hcomm (hv := hV)).1
    (h.elim _ _)
  exact ⟨fun x => W (x, default), funext fun y => (happ W y).symm.trans (by rw [hW]; rfl)⟩

section Entries

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- **At `u = 0` the discs of multiplicity zero remain.** -/
theorem signedTwistedMatrix_zero
    (os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {p : S}
    (hp : p ∈ offCurves (range ∘ α) (range ∘ β))
    (hpos : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
      ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) p φ n → 0 ≤ n) (G : Set (Gen α β)) :
    signedTwistedMatrix os J (fun _ : Fin 1 => p) (fun _ => (0 : ℤ)) G =
      Matrix.of fun y x : G => DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun x y (t : Disc α β J x y) => os.diskSign (x := x) (y := y) J t.1.1 t.2.1) p x.1 y.1
          0 := by
  classical
  refine Matrix.ext fun y x => Eq.symm ?_
  refine (finsum_set_coe_eq_finsum_mem
    {t : Disc α β J x.1 y.1 | IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 0}
    (f := fun t => os.diskSign (x := x.1) (y := y.1) J t.1.1 t.2.1)).trans
      (finsum_congr fun t => ?_)
  obtain ⟨n, hn, hu⟩ := existsUnique_mult t.1.1 hp
  have hn0 := hpos _ _ _ ⟨_, t.2.2⟩ n hn
  have hw : weight (fun _ => (0 : ℤ)) (exponent α β (fun _ : Fin 1 => p) t.1.1) =
      if n = 0 then 1 else 0 := by
    rw [weight, Fin.prod_univ_one, exponent_apply (fun _ => hp) hn, zero_pow_eq]
    exact if_congr (by omega) rfl rfl
  have hiff : t ∈ {t : Disc α β J x.1 y.1 |
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 0} ↔ n = 0 :=
    ⟨fun h => (hu 0 h).symm, fun h => h ▸ hn⟩
  rw [finsum_eq_if, hw, mul_ite, mul_one, mul_zero]
  exact if_congr hiff rfl rfl

end Entries

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d)

/-- **Hat vanishing with signs**: for a set of indices there is a bound such that, at generic paths
of data of a winding, on the part of a generator whose self degrees at a point off the circles are
not all zero and not within the bound, the signed counts of multiplicity zero there are exact, if
the diagram at the point is admissible. -/
theorem exists_signedHatVanishing (A : Finset (Fin k)) :
    ∃ L : ℤ, ∀ (n : ℤ) (h : Fin d → ℝ → ℝ) (hh : F.IsSmallTranslate n h)
      (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
      (hz : F.z ∉ circleSet F.lower ∪ circleSet (F.family A n h))
      (p : X) (hp : p ∉ circleSet F.lower ∪ circleSet (F.family A n h)),
      (hh.diagram hd A hA p hp).IsAdmissible →
      ∀ Δ : AnalyticData (hh.diagram hd A hA F.z hz), Δ.HoldsForGenericPath fun J =>
        ∀ (os : TamedSystem (hh.diagram hd A hA F.z hz))
          (x : (hh.diagram hd A hA F.z hz).Generator),
          (∃ m, m ≠ 0 ∧ (hh.diagram hd A hA p hp).HasDegreeDifference x x m) →
          (∀ m, m ≠ 0 → (hh.diagram hd A hA p hp).HasDegreeDifference x x m → L < |m|) →
          ∀ [Fintype (part (hh.diagram hd A hA F.z hz) x)],
            IsExact (signedTwistedMatrix os J (fun _ : Fin 1 => p) (fun _ => (0 : ℤ))
              (part (hh.diagram hd A hA F.z hz) x)) := by
  obtain ⟨Y, _, _, _, _, _, _, o, hY⟩ := F.exists_realisation_family (ε := 1) hd A (Or.inl rfl)
  obtain ⟨L, hL⟩ := exists_forall_subsingleton_hat o
  refine ⟨L, fun n h hh hA hz p hp hadm Δ => ?_⟩
  have hoff : ∀ q : X, q ∉ circleSet F.lower ∪ circleSet (F.family A n h) →
      q ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) := fun q hq =>
    (hh.diagram hd A hA q hq).w_notMem ⟨0, Nat.one_pos⟩
  -- a marked point in the region of the point
  have hcirc : (⋃ j, range (F.lower j) ∪ range (F.family A n h j)) =
      circleSet F.lower ∪ circleSet (F.family A n h) := iUnion_union_distrib _ _
  obtain ⟨m, hmB, hmC⟩ := Δ.meetsEveryRegion p (hcirc.symm ▸ hp)
  have hmC' : m ∈ connectedComponentIn (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ p :=
    hcirc ▸ hmC
  have hm : m ∉ circleSet F.lower ∪ circleSet (F.family A n h) :=
    connectedComponentIn_subset _ _ hmC'
  let P := hh.diagram hd A hA m hm
  have hmult {a b : Gen F.lower (F.family A n h)} (φ : Cls F.lower (F.family A n h) a b) (j : ℤ) :
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.family A n h) m φ j ↔
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.family A n h) p φ j := by
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have hgm : g m = g p := hg.eq_of_mem_connectedComponentIn
      (fun i => (isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed)
      (hh.isCurveFamily A).isClosed_range (hoff p hp) (by rw [offCurves_eq]; exact hmC)
    rw [hg m (hoff m hm) j, hg p (hoff p hp) j, hgm]
  have hdeg (a b : Gen F.lower (F.family A n h)) (j : ℤ) :
      P.HasDegreeDifference a b j ↔ (hh.diagram hd A hA p hp).HasDegreeDifference a b j := by
    constructor <;> rintro ⟨φ, μ, nw, hμ, hn, e⟩
    · exact ⟨φ, μ, nw, hμ, fun i => (hmult φ _).1 (hn i), e⟩
    · exact ⟨φ, μ, nw, hμ, fun i => (hmult φ _).2 (hn i), e⟩
  have hmadm : P.IsAdmissible := by
    intro φ hφ hpos
    refine hadm φ ⟨hφ.1, ?_, hφ.2.2⟩ hpos
    rintro y ⟨i, rfl⟩
    exact (hφ.1 p ⟨mem_univ p, hp⟩ m (by rwa [← compl_eq_univ_sdiff])).symm.trans
      (hφ.2.1 m ⟨⟨0, Nat.one_pos⟩, rfl⟩)
  have hPo : P.IsDiagramOf o := by
    obtain ⟨D, hD⟩ := hY n h hh.contDiff hh.periodic hh.abs_lt (hh.crosses_lower_family A) m hm
    exact hh.isDiagramOf_diagram hd hA hm hD
  let ΔP : AnalyticData P :=
    { marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      isData := Δ.isData
      meetsEveryRegion := Δ.meetsEveryRegion
      disjoint_closure := Δ.disjoint_closure
      w_mem := fun _ => hmB }
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_both (hL P rfl hPo hmadm ΔP)
    (ΔP.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top)
  refine ⟨U, hU, hUd, fun J hJ os x hx hlarge inst => ?_⟩
  obtain ⟨hsub, hpath, -⟩ := hUP J hJ
  have hpart : part (hh.diagram hd A hA F.z hz) x = part P x := Set.ext fun y =>
    (mem_part_iff (D := hh.diagram hd A hA F.z hz) rfl).trans (mem_part_iff (D := P) rfl).symm
  rw [signedTwistedMatrix_zero os (hoff p hp) fun a b φ ⟨_, u, hu, _⟩ j hj =>
    GLUA.isClassMultiplicity_nonneg ΔP.toNearlySymmetricData hpath hu (hoff p hp) hj]
  have key : ∀ (G : Set P.Generator) [Fintype G], G = part P x →
      IsExact (Matrix.of fun b a : G => tamedCount (D := P) os (0 : Fin 1) J.1 G a b 0) := by
    rintro _ _ rfl
    exact isExact_of_subsingleton_hat (hsub x (hx.imp fun j hj => ⟨hj.1, (hdeg x x j).2 hj.2⟩)
      (fun j hj0 hj => hlarge j hj0 ((hdeg x x j).1 hj)) os (0 : Fin 1))
  refine (congrArg IsExact (Matrix.ext fun b a => ?_)).mp (@key _ inst hpart)
  exact finsum_eq_of_bijective (Equiv.subtypeEquivRight fun t => by exact hmult t.1.1 0)
    (Equiv.bijective _) fun _ => rfl

/-- **Signed hat vanishing at the two high tips** of each wound direction. -/
theorem exists_hatTips {s : ℕ} (e : Fin (s + 1) ↪ Fin k) (i : Fin (s + 1)) :
    HoldsForWindings F fun N _ hw => ∀ Δ : AnalyticData (windDiagram hd (Finset.univ.map e) hw),
      ∀ l : ℤ, l = (N : ℤ) - 1 ∨ l = -((N : ℤ) - 1) → Δ.HoldsForGenericPath fun J =>
        ∀ (os : TamedSystem (windDiagram hd (Finset.univ.map e) hw)) x, IsTorsionAt _ x →
          ∀ [Fintype (part _ x)], IsExact (signedTwistedMatrix os J
            (fun _ : Fin 1 => F.tipPoint (-(N : ℤ)) l (e i)) (fun _ => (0 : ℤ)) (part _ x)) := by
  obtain ⟨L, hL⟩ := exists_signedHatVanishing F hd (Finset.univ.map e)
  have hi : e i ∈ Finset.univ.map e := Finset.mem_map_of_mem e (Finset.mem_univ i)
  refine ⟨L.toNat + 2, fun N hN => ⟨1, one_pos, fun h _ hw Δ l hl => ?_⟩⟩
  have hl' : |l| = (N : ℤ) - 1 := by
    obtain rfl | rfl := hl
    exacts [abs_of_nonneg (by omega), by rw [abs_neg]; exact abs_of_nonneg (by omega)]
  have hlt : |l| < |(-(N : ℤ))| := by
    rw [hl', abs_neg, Nat.abs_cast]
    omega
  obtain ⟨U, hU, hUd, hUP⟩ := hL (-(N : ℤ)) h hw.isSmallTranslate (hw.isPreconnected _)
    (hw.z_notMem _) (F.tipPoint (-(N : ℤ)) l (e i))
    (hw.tipPoint_notMem _ _ _ hlt.le (Or.inl hi)) (hw.isAdmissible_tipPoint hd _ hi hlt) Δ
  refine ⟨U, hU, hUd, fun J hJ os x hx => hUP J hJ os x
    ⟨_, ?_, hw.hasDegreeDifference_tip hi hlt.le hx⟩ fun m hm0 hm => ?_⟩
  · have : l ≠ 0 := by rintro rfl; simp only [abs_zero] at hl'; omega
    omega
  · obtain ⟨c, rfl⟩ := hw.exists_eq_mul_of_hasDegreeDifference_tip hi hlt.le hx hm
    have hc : 1 ≤ |c| := Int.one_le_abs fun c0 => hm0 (by rw [c0, mul_zero, mul_zero])
    rw [abs_mul, abs_mul, hl', abs_two]
    have := mul_le_mul_of_nonneg_left hc (show (0 : ℤ) ≤ (N : ℤ) - 1 by omega)
    omega

end FloerTheory.TwistedInfinity

end

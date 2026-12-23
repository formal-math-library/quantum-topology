import Canon.Lemmas.FurtherNotions.SingularManifold.Proofs.WallFamily

/-!
# The walls of the cut-open strata are identified with the links

The cones at the distance `a / 2` identify every wall of a cut-open stratum with the pulled back
links, as a vertex tuple demands.

## Main results

* `ConeMaps.CollarSystem.IsBody.isWallMap`: the identification of a wall.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {i : Fin k} {j : Fin (k + 1)}
  {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- The cones at the distance `a / 2` identify a wall of the cut-open stratum with the pulled back
links. -/
theorem IsBody.isWallMap [CompactSpace M] [T2Space M] (hS : S.IsSingularManifold)
    (B : C.IsBody r β) (h : (j : ℕ) ≤ i) : IsWallMap k i
      (X.toStructuredShape.wallDomain i (linkIdx h) (C.graph β r i.succ)) (C.wallGraph β r h) := by
  classical
  have ha := C.pos
  set D := X.toStructuredShape.wallDomain i (linkIdx h) (C.graph β r i.succ)
  let fam : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ) → FamilyVector n 0 := fun v =>
    (((C.cut β r i.succ v).1, (fun _ => 1 / 2, ExtSimplex.vertex 0)), ((C.cut β r i.succ v).2, 0))
  have hfam : ∀ {v v'}, fam v = fam v' → v = v' := fun {v v'} e => B.injective_cut i.succ
    (Prod.ext (congrArg (fun p => p.1.1) e) (congrArg (fun p => p.2.1) e))
  have key : ∀ p : D, ∃ v w, v.1 ∈ C.core i.succ ∧
      (S.label v.1, p.1.2) ∈ X.toStructuredShape.linkVectors i (linkIdx h) ∧
        C.IsWallVector h v p.1.2 w ∧ p.1.1 = fam v := by
    rintro ⟨p, zS, ⟨v, hv, rfl⟩, zE, hE, hx, rfl⟩
    have hq : (S.label v.1, zE.1.1) ∈ X.toStructuredShape.linkVectors i (linkIdx h) :=
      ⟨zE, hE, Prod.ext (hx.trans (S.proj_frame v.1 v.2)) rfl⟩
    obtain ⟨w, hw⟩ := exists_isWallVector hS C h v hq
    exact ⟨v, w, hv, hq, hw, rfl⟩
  choose V W hV hVq hW hp using key
  let ι : FamilyVector n 0 × PointVector → PointVector := fun p =>
    if hp : p ∈ D then C.cut β r j (W ⟨p, hp⟩) else 0
  have hι : ∀ p (hp : p ∈ D), ι p = C.cut β r j (W ⟨p, hp⟩) := fun p hp => dif_pos hp
  refine ⟨ι, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨v, q, w, hv, hq, hw, rfl⟩
      have hD : (fam v, q) ∈ D := by
        obtain ⟨zE, hE, he⟩ := id hq
        exact ⟨_, ⟨v, hv, rfl⟩, zE, hE, (congrArg Prod.fst he).trans (S.proj_frame v.1 v.2).symm,
          Prod.ext rfl (congrArg Prod.snd he).symm⟩
      refine ⟨_, hD, Prod.ext rfl ?_⟩
      have e1 : V ⟨_, hD⟩ = v := hfam (hp ⟨_, hD⟩).symm
      have e2 := hW ⟨_, hD⟩
      rw [e1] at e2
      show ι (fam v, q) = C.cut β r j w
      rw [hι _ hD, e2.unique hw]
    · rintro ⟨p, hpD, rfl⟩
      refine ⟨V ⟨p, hpD⟩, p.2, W ⟨p, hpD⟩, hV _, hVq _, hW _,
        Prod.ext (Prod.ext (hp ⟨p, hpD⟩) rfl) (hι p hpD)⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun p => ?_)
    have e : D.domRestrict ι = fun p => C.cut β r j (W p) := funext fun p => hι p.1 p.2
    rw [e]
    refine ((B.continuous_cut j).tendsto _).comp ((hW p).tendsto hS hW ?_
      ((continuous_snd.comp continuous_subtype_val).tendsto p))
    refine B.tendsto_of_tendsto_cut hV ?_
    have hc : Continuous fun p : D => (p.1.1.1.1, p.1.1.2.1) :=
      have h1 := continuous_fst.comp (continuous_subtype_val (p := (· ∈ D)))
      (continuous_fst.comp (continuous_fst.comp h1)).prodMk
        (continuous_fst.comp (continuous_snd.comp h1))
    have e2 : (fun p => C.cut β r i.succ (V p)) = fun p : D => (p.1.1.1.1, p.1.1.2.1) :=
      funext fun p => (congrArg (fun f : FamilyVector n 0 => (f.1.1, f.2.1)) (hp p)).symm
    have h3 := hc.tendsto p
    rw [← e2] at h3
    rwa [← congrFun e2 p] at h3
  · intro p hpD p' hpD' e
    have e1 : C.cut β r j (W ⟨p, hpD⟩) = C.cut β r j (W ⟨p', hpD'⟩) := by
      rw [← hι, ← hι]
      exact congrArg Prod.fst e
    have h1 := hW ⟨p', hpD'⟩
    rw [← B.injective_cut j e1] at h1
    obtain ⟨h2, h3⟩ := (hW ⟨p, hpD⟩).eq_of_eq hS (hVq _) h1
    exact Prod.ext ((hp ⟨p, hpD⟩).trans ((congrArg fam h2).trans (hp ⟨p', hpD'⟩).symm)) h3
  · intro p hpD
    obtain ⟨h1, h2, h3⟩ := (hW ⟨p, hpD⟩).tangentMap_foot (hVq _)
    have h4 : C.height i j (W ⟨p, hpD⟩).1 < C.a := by linarith
    obtain ⟨h5, h6⟩ := B.indicator_cut h ⟨(V ⟨p, hpD⟩).1⟩ h4
    rw [h3] at h5 h6
    rw [hι p hpD, h5, h6]
    refine ⟨(congrArg (fun f : FamilyVector n 0 => f.1.1) (hp ⟨p, hpD⟩)).symm,
      (congrArg (fun f : FamilyVector n 0 => f.2.1) (hp ⟨p, hpD⟩)).symm, ?_, ?_⟩
    · rw [B.cut_fst_radialCoord h, h1, levelOff_of_le ha (by linarith), stretch,
        min_eq_right (by linarith)]
      ring
    · exact (B.cut_snd_radialCoord h h4).trans h2
  · intro p hpD p' hpD' e1 e2
    have h1 : (V ⟨p, hpD⟩).1 = (V ⟨p', hpD'⟩).1 := B.injective_fst_cut i.succ
      ((congrArg (fun f : FamilyVector n 0 => f.1.1) (hp ⟨p, hpD⟩)).symm.trans
        ((congrArg Prod.fst e1).trans
          (congrArg (fun f : FamilyVector n 0 => f.1.1) (hp ⟨p', hpD'⟩))))
    obtain ⟨⟨hs, hy⟩, -⟩ := hW ⟨p, hpD⟩
    obtain ⟨⟨hs', hy'⟩, -⟩ := hW ⟨p', hpD'⟩
    have h2 : (W ⟨p, hpD⟩).1 = (W ⟨p', hpD'⟩).1 := by
      refine Subtype.ext (hy.trans (Eq.trans ?_ hy'.symm))
      congr 3
      exact Subtype.ext (Prod.ext (congrArg (C.offWalls (i - j)) e2) h1)
    rw [hι p hpD, hι p' hpD']
    exact congrArg (fun y => mapFirst (stretch C.a) (k - j) (C.profile β j y)) h2
  · intro s e
    let R : Set ((((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ)) × (ℕ → ℝ)) :=
      {z | ∃ v q w, (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h) ∧
        C.IsWallVector h v q w ∧ (fam v).1 = s ∧ q.1 = e ∧
        z = (((fam v).2, q.2), (C.cut β r j w).2)}
    have hR : ∀ z ∈ R, ∀ z' ∈ R, ∀ c d : ℝ, c • z + d • z' ∈ R := by
      rintro _ ⟨⟨x, v⟩, ⟨e, u⟩, ⟨y, w⟩, hq, hw, rfl, rfl, rfl⟩
        _ ⟨⟨x', v'⟩, ⟨e', u'⟩, ⟨y', w'⟩, hq', hw', hs', he', rfl⟩ c d
      obtain rfl : x' = x := B.injective_fst_cut i.succ (congrArg Prod.fst hs')
      obtain rfl : e' = e := he'
      obtain rfl : y' = y := Subtype.ext (hw'.1.2.trans hw.1.2.symm)
      have h1 := hw.smul_add hw' c d
      have h2 := (C.offWalls_mem_link h fun _ hp => nonneg_of_mem_linkVectors hq hp).1 h1.2
      refine ⟨_, _, _, ⟨_, h2, Prod.ext (S.proj_frame _ _) rfl⟩, h1, rfl, rfl, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) ?_
      · exact (snd_cut_smul_add C β r v v' c d).symm
      · show c • (0 : Fin n → ℝ) + d • (0 : Fin n → ℝ) = 0
        simp
      · exact (snd_cut_smul_add C β r w w' c d).symm
    obtain ⟨L, hL⟩ := exists_linearMap_of_relation hR fun b hb => by
      have h1 := hR _ hb _ hb 0 0
      rw [zero_smul, add_zero] at h1
      obtain ⟨v, q, w, -, hw, hs, he, h2⟩ := hb
      obtain ⟨v', q', w', -, hw', hs', he', h3⟩ := h1
      obtain rfl : v = v' := hfam (Prod.ext (hs.trans hs'.symm)
        ((congrArg (fun z => z.1.1) h2).symm.trans (congrArg (fun z => z.1.1) h3)))
      obtain rfl : q = q' := Prod.ext (he.trans he'.symm)
        ((congrArg (fun z => z.1.2) h2).symm.trans (congrArg (fun z => z.1.2) h3))
      obtain rfl := hw.unique hw'
      exact (congrArg Prod.snd h2).trans (congrArg Prod.snd h3).symm
    refine ⟨L, fun p hpD h1 h2 => hL ((p.1.2, p.2.2), (ι p).2) ⟨V ⟨p, hpD⟩, p.2, W ⟨p, hpD⟩,
      hVq _, hW _, (congrArg Prod.fst (hp ⟨p, hpD⟩)).symm.trans h1, h2, ?_⟩⟩
    rw [hι p hpD, ← hp]
  · intro p₀ hp₀
    obtain ⟨U, N, Ψ, hU, hs, hΨ, H⟩ := B.exists_isSmoothFamily_cut hS h (V ⟨p₀, hp₀⟩).1
    obtain ⟨O, σ, hO, hsO, hσ, hσU, hσe⟩ := exists_continuousOn_leftInverse
      (d := n - (i.succ : ℕ)) (B.continuous_fst_cut i.succ)
      (C.isCompact_le i.succ (C.a / 2) (by linarith)) (B.injective_fst_cut i.succ).injOn
      (hV ⟨p₀, hp₀⟩) hU hs
    have hf : ∀ p (hpD : p ∈ D), p.1.1.1 =
        mapFirst (stretch C.a) (k - i.succ) (C.profile β i.succ (V ⟨p, hpD⟩).1) := fun p hpD =>
      congrArg (fun f : FamilyVector n 0 => f.1.1) (hp ⟨p, hpD⟩)
    refine ⟨Prod.fst ⁻¹' O, hO.preimage continuous_fst, ?_, N, r, fun s => Ψ (σ s.1),
      hΨ.comp_param (hσ.comp continuous_fst.continuousOn fun _ hs => hs) fun _ hs => hσU hs,
      fun p hpD hpO h0 => ?_⟩
    · rw [mem_preimage, hf _ hp₀]
      exact hsO
    · rw [mem_preimage, hf _ hpD] at hpO
      have e1 : σ p.1.1.1 = (V ⟨p, hpD⟩).1 := by
        rw [hf _ hpD]
        exact hσe _ (hV ⟨p, hpD⟩) hpO
      have hVU := hσU hpO
      rw [hσe _ (hV ⟨p, hpD⟩) hpO] at hVU
      beta_reduce
      rw [e1, hι p hpD]
      refine H _ _ _ hVU ((B.isProfile i.succ).immersive _ ?_) (hVq ⟨p, hpD⟩) (hW ⟨p, hpD⟩)
      refine (extendZero_injective r ?_).trans (map_zero _).symm
      have h1 : (C.cut β r i.succ (V ⟨p, hpD⟩)).2 = 0 :=
        (congrArg (fun f : FamilyVector n 0 => f.2.1) (hp ⟨p, hpD⟩)).symm.trans
          (congrArg Prod.fst h0)
      refine h1.trans ?_
      funext q
      simp [extendZero]

end ConeMaps.CollarSystem

end CobordismSingularities

import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Links2.BHMV.Contraction
import Canon.Lemmas.Links2.Collar.Heights
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.RelKauffman.Frame

/-!
# The skein algebra of the boundary acts on the state space of standard handlebodies

A framed link in a collar of the boundary can be pushed out of the handlebodies, together with the
links outside them.  So the action of the skein algebra of the boundary on the skein module of the
handlebodies passes to the state space.

## Main results

* `Published2.BHMV.exists_pairing_collarAction`: the pairing of `x · u` with a link outside is the
  pairing of `u` with another one, for the class `x` of a framed link.
* `Published2.BHMV.radical_le_comap_collarAction`: the action preserves the radical.
* `Published2.BHMV.exists_algHom_skeinAction`: the skein algebra acts on the state space.
* `Published2.BHMV.ofLink_empty_ne_zero`: the vector of the handlebodies is not zero.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.BHMV

open Export Skein Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {oF : Manifold.Orientation I F} {genera : List ℕ}
  {e : F × ℝ → standardHandlebodies genera}

/-- The boundary surface of a collar of a Hausdorff manifold is a Hausdorff space. -/
theorem t2Space_of_isBoundaryCollar
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) : T2Space F :=
  T2Space.of_injective_continuous (f := fun x => e (x, 0))
    (fun _ _ hxy => congrArg Prod.fst (h.1.2.1 hxy))
    (h.1.1.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))

/-- The class of a framed link of the thickened surface is that of one above any given height. -/
theorem exists_mk_eq_above [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L' : Set (F × ℝ)) ⊆ {q | a < q.2} ∧
      SkeinModule.mk (thickenedOrientation oF) R A L' =
        SkeinModule.mk (thickenedOrientation oF) R A L := by
  have hid : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (id : F × ℝ → F × ℝ) := contMDiff_id
  have hido : (thickenedOrientation oF).Preserves (thickenedOrientation oF) (id : F × ℝ → F × ℝ) :=
    Manifold.Orientation.Preserves.id _
  have hc := Collar.contDiff_lift_add a
  have hd := Collar.deriv_lift_add_pos a
  have hL' := FramedLink.coe_map (Collar.contMDiff_level hid hc)
    (Collar.injective_level injective_id hd) (Collar.preserves_level hid hido hc hd) L
  refine ⟨L.map fun p : F × ℝ => id (p.1, Collar.lift p.2 + a), ?_, ?_⟩
  · rw [hL']
    rintro _ ⟨p, -, rfl⟩
    show a < Collar.lift p.2 + a
    linarith [Collar.one_lt_lift p.2]
  · refine Collar.mk_eq_of_level_family R A hid injective_id hido hc contDiff_id hd
      Height.deriv_id_pos (S := univ) (fun _ _ => mem_univ _) (C := ∅)
      (by rw [FramedLink.coe_empty]; exact disjoint_empty _) L ?_ ?_
    · rw [hL', FramedLink.coe_empty, union_empty]
    · rw [FramedLink.coe_empty, union_empty]
      exact (image_id _).symm

/-- The maps of a smooth flow of `ℝ³` preserve the orientation. -/
private theorem preserves_flow {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (t : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) (Θ t) := by
  have h := Manifold.Orientation.euclidean_preserves_of_isotopy (F := fun u => Θ (u * t))
    (G := fun u => Θ (-(u * t)))
    (hΘ.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
    (fun u => (hΘ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (fun u p => by rw [← hadd, neg_add_cancel, h0]) fun p => by rw [zero_mul, h0]
  simpa using h

/-- **Pushing the collar out.**  For every framed link `L` of the thickened surface and every framed
link `V` outside the handlebodies there is a framed link `V'` outside such that the pairing of
`[L] · u` with `V` is the pairing of `u` with `V'`, for all skeins `u` of the handlebodies. -/
theorem exists_pairing_collarAction [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (V' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hV' : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
        (V' : Set (EuclideanSpace ℝ (Fin 3)))),
      ∀ u, StandardStateSpace.pairing genera R A V hV
          (collarAction h.1 R A (SkeinModule.mk (thickenedOrientation oF) R A L) u) =
        StandardStateSpace.pairing genera R A V' hV' u := by
  obtain ⟨Θ, hΘ, h0, hadd, hin⟩ := exists_contraction genera
  have hΘt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := fun t =>
    contMDiff_iff_contDiff.2 (hΘ.comp (contDiff_const.prodMk contDiff_id))
  have hinv : ∀ t x, Θ (-t) (Θ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  have hinv' : ∀ t x, Θ t (Θ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, h0]
  have hinj : ∀ t, Injective (Θ t) := fun t => LeftInverse.injective (hinv t)
  have hpres := preserves_flow hΘ h0 hadd
  -- the handlebodies move into a compact part of themselves
  have hmem : ∀ t, 0 ≤ t → ∀ x ∈ standardHandlebodies genera, Θ t x ∈ standardHandlebodies genera :=
    fun t ht x hx => ht.eq_or_lt.elim (fun ht => by rwa [← ht, h0]) fun ht =>
      hin t ht x (subset_closure hx)
  let φ : ℝ → standardHandlebodies genera → standardHandlebodies genera := fun u x =>
    ⟨Θ (u ^ 2) x, hmem _ (sq_nonneg u) x x.2⟩
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × standardHandlebodies genera => φ p.1 p.2 := by
    refine Manifold.contMDiff_opens_iff.2 ?_
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
        fun p : ℝ × standardHandlebodies genera => (p.1 ^ 2, (p.2 : EuclideanSpace ℝ (Fin 3))) :=
      ((contDiff_id.pow 2).contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_subtype_val.comp contMDiff_snd)
    exact hΘ.contMDiff.comp h1
  have hφu : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ (φ u) := fun u =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hφi : ∀ u, Injective (φ u) := fun u x y hxy =>
    Subtype.ext (hinj _ (congrArg Subtype.val hxy))
  have hφo : ∀ u, (standardHandlebodiesOrientation genera).Preserves
      (standardHandlebodiesOrientation genera) (φ u) := fun u =>
    Manifold.Orientation.preserves_restrictOpens_of_eq ((hΘt (u ^ 2)).of_le (by simp))
      (fun x => hpres _ x) fun _ => rfl
  -- they move below the height `b` of the collar
  have hK : IsCompact {x : standardHandlebodies genera | (x : EuclideanSpace ℝ (Fin 3)) ∈
      Θ 1 '' closure (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))} := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert (isCompact_closure_standardHandlebodies genera).image (hΘt 1).continuous using 1
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨Θ 1 x, hin 1 one_pos x hx⟩, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.exists_disjoint hK
  have hφ1 : ∀ x, (φ 1 x : EuclideanSpace ℝ (Fin 3)) = Θ 1 x := fun x => by
    show Θ (1 ^ 2) x = _
    rw [one_pow]
  have hlow : ∀ x, φ 1 x ∉ e '' {p | b < p.2} := fun x hx => by
    have hx' : (φ 1 x : EuclideanSpace ℝ (Fin 3)) ∈
        Θ 1 '' closure (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3))) :=
      ⟨x, subset_closure x.2, (hφ1 x).symm⟩
    exact Set.disjoint_left.1 hb hx' hx
  -- the link of the collar is put above this height
  obtain ⟨L', hL', hLL'⟩ := exists_mk_eq_above (oF := oF) R A (b + 1) L
  have hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p => (e p : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_subtype_val.comp h.1.1.contMDiff
  have hji : Injective fun p => (e p : EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective.comp h.1.2.1
  have hjo : (thickenedOrientation oF).Preserves (Manifold.Orientation.euclidean 3)
      fun p => (e p : EuclideanSpace ℝ (Fin 3)) := fun p =>
    ((Manifold.Orientation.euclidean 3).restrictOpens_preserves (standardHandlebodies genera)
      (e p)).comp (h.1.2.2.1 p) ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
        (h.1.1.contMDiff.mdifferentiable (by simp) _)
  have hU := FramedLink.coe_map_union hj hji hjo L' (L' := V) (hV.mono_left (by
    rintro _ ⟨p, rfl⟩
    exact (e p).2))
  set U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    (L'.map fun p => (e p : EuclideanSpace ℝ (Fin 3))).union V with hUdef
  have hV' := FramedLink.coe_map (hΘt (-1)) (hinj (-1)) (hpres (-1)) U
  refine ⟨U.map (Θ (-1)), ?_, fun u => ?_⟩
  · rw [hV', Set.disjoint_right]
    rintro _ ⟨y, hy, rfl⟩ hyH
    have hy1 : (φ 1 ⟨_, hyH⟩ : EuclideanSpace ℝ (Fin 3)) = y := by rw [hφ1, hinv']
    rw [hU] at hy
    rcases hy with ⟨p, hp, hpy⟩ | hy
    · refine hlow ⟨_, hyH⟩ ⟨p, ?_, Subtype.ext (hpy.trans hy1.symm)⟩
      have : b + 1 < p.2 := hL' hp
      show b < p.2
      linarith
    · exact Set.disjoint_left.1 hV (hy1 ▸ (φ 1 ⟨_, hyH⟩).2) hy
  -- the pairings agree on the classes of framed links
  · refine LinearMap.congr_fun (SkeinModule.hom_ext (standardHandlebodiesOrientation genera) R A
      (g := (StandardStateSpace.pairing genera R A V hV).comp
        (collarAction h.1 R A (SkeinModule.mk (thickenedOrientation oF) R A L)))
      (g' := StandardStateSpace.pairing genera R A _ _) fun K => ?_) u
    have hφ0 : φ 0 = id := funext fun x => Subtype.ext (by
      show Θ (0 ^ 2) x = x
      rw [zero_pow two_ne_zero, h0])
    have hK : SkeinModule.mk (standardHandlebodiesOrientation genera) R A K =
        SkeinModule.mk (standardHandlebodiesOrientation genera) R A (K.map (φ 1)) := by
      have h1 := SkeinModule.map_eq_of_family (R := R) (A := A) hφ (fun u _ => hφi u)
        fun u _ => hφo u
      rw [hφ0, SkeinModule.map_id] at h1
      rw [← SkeinModule.map_mk (hφu 1) (hφi 1) (hφo 1), ← h1]
      rfl
    have hKφ := FramedLink.coe_map (hφu 1) (hφi 1) (hφo 1) K
    have hL'e := FramedLink.coe_map h.1.1.contMDiff h.1.2.1 h.1.2.2.1 L'
    have hd : Disjoint (e '' {q | b + 1 ≤ q.2}) ((K.map (φ 1) : FramedLink (𝓡 3)
        (standardHandlebodies genera)) : Set (standardHandlebodies genera)) := by
      rw [hKφ, Set.disjoint_right]
      rintro _ ⟨x, -, rfl⟩ ⟨q, hq, hqx⟩
      have : b + 1 ≤ q.2 := hq
      exact hlow x ⟨q, show b < q.2 by linarith, hqx⟩
    have hW : (((L'.map e).union (K.map (φ 1)) : FramedLink (𝓡 3) (standardHandlebodies genera)) :
        Set (standardHandlebodies genera)) = e '' (L' : Set (F × ℝ)) ∪
          ((K.map (φ 1) : FramedLink (𝓡 3) (standardHandlebodies genera)) :
            Set (standardHandlebodies genera)) := by
      rw [FramedLink.coe_union, hL'e]
      rw [hL'e]
      exact hd.mono_left (image_mono fun q hq => (show b + 1 < q.2 from hL' hq).le)
    rw [LinearMap.comp_apply, ← hLL', hK, collarAction_mk_mk_of_height h.1 R A hL' hd hW, ← hK,
      StandardStateSpace.pairing_mk, StandardStateSpace.pairing_mk]
    have hΘ1 : SkeinModule.map (Manifold.Orientation.euclidean 3) (Manifold.Orientation.euclidean 3)
        R A (Θ (-1)) = LinearMap.id := by
      have h1 := SkeinModule.map_eq_of_family (R := R) (A := A)
        (o := Manifold.Orientation.euclidean 3) (o' := Manifold.Orientation.euclidean 3)
        (G := fun u => Θ (-u))
        (hΘ.contMDiff.comp (ContMDiff.prodMk_space
          (contDiff_neg.contMDiff.comp contMDiff_fst) contMDiff_snd))
        (fun u _ => hinj _) fun u _ => hpres _
      rw [neg_zero, show Θ 0 = id from funext h0, SkeinModule.map_id] at h1
      exact h1.symm
    refine (LinearMap.congr_fun hΘ1 _).symm.trans ?_
    refine SkeinModule.map_mk_of_coe_eq (hΘt (-1)) (hinj (-1)) (hpres (-1)) ?_
    rw [StandardStateSpace.coe_linkWith rfl, StandardStateSpace.coe_linkWith rfl, hV', hU, hW, hKφ]
    simp only [image_union, image_image, hφ1, hinv]
    exact (union_comm _ _).trans (union_right_comm _ _ _)

/-- **The action preserves the radical.**  A skein of the boundary surface carries the skeins that
pair to zero with all framed links outside to such skeins. -/
theorem radical_le_comap_collarAction [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) (x : SkeinAlgebra oF R A) :
    StandardStateSpace.radical genera R A ≤
      (StandardStateSpace.radical genera R A).comap (collarAction h.1 R A x) := by
  intro u hu
  rw [Submodule.mem_comap]
  refine SkeinModule.induction_on (thickenedOrientation oF) R A
    (p := fun x => collarAction h.1 R A x u ∈ StandardStateSpace.radical genera R A) x (fun L => ?_)
    (fun x y hx hy => ?_) fun r x hx => ?_
  · simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker] at hu ⊢
    intro V hV
    obtain ⟨V', hV', hpair⟩ := exists_pairing_collarAction h R A L hV
    rw [hpair, hu V' hV']
  · rw [map_add, LinearMap.add_apply]
    exact add_mem hx hy
  · rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx

/-- The vector of a skein of the standard handlebodies in their state space, as a linear map. -/
def skeinVector (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule (standardHandlebodiesOrientation genera) R A →ₗ[R] StandardStateSpace genera R A :=
  (StandardStateSpace.radical genera R A).mkQ

theorem skeinVector_mk (R : Type*) [CommRing R] (A : Rˣ)
    (K : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    skeinVector genera R A (SkeinModule.mk _ R A K) = StandardStateSpace.ofLink R A K :=
  rfl

theorem skeinVector_surjective (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    Surjective (skeinVector genera R A) :=
  Submodule.mkQ_surjective _

/-- The vector of the handlebodies is not zero. -/
theorem ofLink_empty_ne_zero (genera : List ℕ) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    StandardStateSpace.ofLink (genera := genera) R A ∅ ≠ 0 := by
  intro h
  have h1 : SkeinModule.mk (standardHandlebodiesOrientation genera) R A ∅ ∈
      StandardStateSpace.radical genera R A := (Submodule.Quotient.mk_eq_zero _).1 h
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker] at h1
  have h2 := h1 ∅ (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  rw [StandardStateSpace.pairing_mk] at h2
  have h3 := congrArg (SkeinModule.bracketEquiv A) h2
  have h4 : StandardStateSpace.linkWith genera ∅
      (by rw [FramedLink.coe_empty]; exact disjoint_empty _) ∅ = ∅ := FramedLink.ext (by
    rw [StandardStateSpace.coe_linkWith (FramedLink.coe_empty), FramedLink.coe_empty,
      FramedLink.coe_empty, image_empty, empty_union])
  rw [h4, SkeinModule.bracketEquiv_mk, map_zero, FramedLink.bracket_empty] at h3
  exact one_ne_zero h3

/-- The endomorphism of the state space that a skein `x` of the boundary surface induces. -/
def skeinAction [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) (x : SkeinAlgebra oF R A) : Module.End R (StandardStateSpace genera R A) :=
  (StandardStateSpace.radical genera R A).mapQ (StandardStateSpace.radical genera R A) _
    (radical_le_comap_collarAction h R A x)

theorem skeinAction_skeinVector [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) (x : SkeinAlgebra oF R A)
    (u : SkeinModule (standardHandlebodiesOrientation genera) R A) :
    skeinAction h R A x (skeinVector genera R A u) =
      skeinVector genera R A (collarAction h.1 R A x u) :=
  rfl

/-- The skein algebra of the boundary surface acts on the state space. -/
theorem exists_algHom_skeinAction [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (StandardStateSpace genera R A),
      ∀ x, ρ x = skeinAction h R A x := by
  have key : ∀ {f g : Module.End R (StandardStateSpace genera R A)},
      (∀ u, f (skeinVector genera R A u) = g (skeinVector genera R A u)) → f = g :=
    fun {f g} hfg => LinearMap.ext fun v => by
      obtain ⟨u, rfl⟩ := skeinVector_surjective genera R A v
      exact hfg u
  refine ⟨AlgHom.ofLinearMap
    { toFun := skeinAction h R A
      map_add' := fun x y => key fun u => ?_
      map_smul' := fun r x => key fun u => ?_ } (key fun u => ?_) fun x y => key fun u => ?_,
    fun x => rfl⟩
  · rw [LinearMap.add_apply, skeinAction_skeinVector, skeinAction_skeinVector,
      skeinAction_skeinVector, map_add, LinearMap.add_apply, map_add]
  · rw [LinearMap.smul_apply, skeinAction_skeinVector, skeinAction_skeinVector, map_smul,
      LinearMap.smul_apply, map_smul, RingHom.id_apply]
  · show skeinAction h R A 1 _ = _
    rw [skeinAction_skeinVector, map_one, Module.End.one_apply, Module.End.one_apply]
  · show skeinAction h R A (x * y) _ = (skeinAction h R A x * skeinAction h R A y) _
    rw [Module.End.mul_apply, skeinAction_skeinVector, skeinAction_skeinVector,
      skeinAction_skeinVector, map_mul, Module.End.mul_apply]

end Published2.BHMV

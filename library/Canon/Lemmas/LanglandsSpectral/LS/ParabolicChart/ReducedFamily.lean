import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.SectionSpace

/-!
# Universal reductions of a family

A family of torsors with a frame that determines its maps has finitely many universal reductions
to a closed subgroup, over the open sets of orbit points of its universal section, and they are
determined by the images of the frame.

## Main results

* `LanglandsSpectral.OrbitChart.exists_reducedFamilies`
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)

/-- The equations of a reduction of a point hold on it. -/
theorem map_point_eq_counit {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
    {U : AffineTorsor k H' B} {r : HomAlong π (AlgHom.id k B) T U} {ψ : O.Q →ₐ[k] T.A}
    (hk : RingHom.ker r.toAlgHom = O.pointIdeal ψ) (x : O.Q) :
    r.toAlgHom (ψ x) = algebraMap k U.A (Coalgebra.counit (R := k) (x : H)) := by
  rw [← sub_eq_zero, ← r.toAlgHom.commutes, ← map_sub]
  exact (hk.symm ▸ Ideal.subset_span ⟨x, rfl⟩ :
    ψ x - algebraMap k T.A (Coalgebra.counit (R := k) (x : H)) ∈ RingHom.ker r.toAlgHom)

variable {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k}
  {C : TwoChartCurve k} {a : ℕ}

/-- The orbit points of a reduction along a map out of a reduced family are the images of its. -/
theorem comp_points_eq {B R : Type u} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    {V : TwoChartTorsor H C B} {U : TwoChartTorsor H' C B} {r : FamilyAlong π V U}
    {φ₀ : O.Q →ₐ[k] V.P₀.A} {φ₁ : O.Q →ₐ[k] V.P₁.A}
    (hk₀ : RingHom.ker r.hom₀.toAlgHom = O.pointIdeal φ₀)
    (hk₁ : RingHom.ker r.hom₁.toAlgHom = O.pointIdeal φ₁) (hφ : O.IsFamilySection V φ₀ φ₁)
    {T : TwoChartTorsor H C R} {U' : TwoChartTorsor H' C R} (r' : FamilyAlong π T U')
    {ψ : B →ₐ[k] R} {K : TwoChartTorsor.Hom ψ V T} {h : TwoChartTorsor.Hom ψ U U'}
    (hK : r.Commutes r' K h) {χ₀ : O.Q →ₐ[k] T.P₀.A} {χ₁ : O.Q →ₐ[k] T.P₁.A}
    (hχ : O.IsFamilySection T χ₀ χ₁)
    (e₀ : ∀ x : O.Q, r'.hom₀.toAlgHom (χ₀ x) =
      algebraMap k U'.P₀.A (Coalgebra.counit (R := k) (x : H)))
    (e₁ : ∀ x : O.Q, r'.hom₁.toAlgHom (χ₁ x) =
      algebraMap k U'.P₁.A (Coalgebra.counit (R := k) (x : H))) :
    K.map₀.comp φ₀ = χ₀ ∧ K.map₁.comp φ₁ = χ₁ := by
  constructor
  · refine FamilyAlong.eq_of_map_eq_counit O r'.hom₀ (hφ.map K).isEquivariant₀ hχ.isEquivariant₀
      (fun x ↦ ?_) e₀
    show (r'.hom₀.toAlgHom.comp K.map₀) (φ₀ x) = _
    rw [hK.comp₀, AlgHom.comp_apply, O.map_point_eq_counit hk₀, AlgHom.commutes]
  · refine FamilyAlong.eq_of_map_eq_counit O r'.hom₁ (hφ.map K).isEquivariant₁ hχ.isEquivariant₁
      (fun x ↦ ?_) e₁
    show (r'.hom₁.toAlgHom.comp K.map₁) (φ₁ x) = _
    rw [hK.comp₁, AlgHom.comp_apply, O.map_point_eq_counit hk₁, AlgHom.commutes]

section Member

variable {O} {B P : Type u} [CommRing B] [Algebra k B] [CommRing P] [Algebra k P]
  {T : TwoChartTorsor H C B} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
  (hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (T' : TwoChartTorsor H C R)
    (ψ ψ' : B →ₐ[k] R) (h : TwoChartTorsor.Hom ψ T T') (h' : TwoChartTorsor.Hom ψ' T T'),
    (∀ j, h.mapPair (v j) = h'.mapPair (v j)) → ψ = ψ' ∧ h.maps = h'.maps)
  {κ : B →ₐ[k] P} {TP : TwoChartTorsor H C P} (hP : TwoChartTorsor.Hom κ T TP)
  {ψ₀ : O.Q →ₐ[k] TP.P₀.A} {ψ₁ : O.Q →ₐ[k] TP.P₁.A} (hsec : O.IsFamilySection TP ψ₀ ψ₁)
  (huniv : ∀ (S : Type u) [CommRing S] [Algebra k S] (θ : B →ₐ[k] S)
    (T' : TwoChartTorsor H C S) (h : TwoChartTorsor.Hom θ T T') (φ₀ : O.Q →ₐ[k] T'.P₀.A)
    (φ₁ : O.Q →ₐ[k] T'.P₁.A), O.IsFamilySection T' φ₀ φ₁ →
    ∃! χ : P →ₐ[k] S, χ.comp κ = θ ∧ ∃ h' : TwoChartTorsor.Hom χ TP T',
      (h'.comp hP).maps = h.maps ∧ h'.map₀.comp ψ₀ = φ₀ ∧ h'.map₁.comp ψ₁ = φ₁)
  {g : P} {V : TwoChartTorsor H C (Localization.Away g)}
  (hV : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k P (Localization.Away g)) TP V)
  {U : TwoChartTorsor H' C (Localization.Away g)} {r : FamilyAlong π V U}
  (hr₀ : Function.Surjective r.hom₀.toAlgHom) (hr₁ : Function.Surjective r.hom₁.toAlgHom)
  (hr : Function.Surjective r.hom.toAlgHom)
  (hk₀ : RingHom.ker r.hom₀.toAlgHom = O.pointIdeal (hV.map₀.comp ψ₀))
  (hk₁ : RingHom.ker r.hom₁.toAlgHom = O.pointIdeal (hV.map₁.comp ψ₁))
  (hk : RingHom.ker r.hom.toAlgHom = O.pointIdeal (V.ι₀.toAlgHom.comp (hV.map₀.comp ψ₀)))
  (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

include hext hsec huniv hr₀ hr₁ hr hk₀ hk₁ hk hσ hc hμ htop in
/-- A change of parameters of a reduction comes from the universal one over the points where the
parameter of its section is invertible. -/
theorem isUnit_iff_exists_hom {T' : TwoChartTorsor H C R} {U' : TwoChartTorsor H' C R}
    (r' : FamilyAlong π T' U') {φ₀ : O.Q →ₐ[k] T'.P₀.A} {φ₁ : O.Q →ₐ[k] T'.P₁.A}
    (hφ : O.IsFamilySection T' φ₀ φ₁)
    (he₀ : ∀ x : O.Q, r'.hom₀.toAlgHom (φ₀ x) =
      algebraMap k U'.P₀.A (Coalgebra.counit (R := k) (x : H)))
    (he₁ : ∀ x : O.Q, r'.hom₁.toAlgHom (φ₁ x) =
      algebraMap k U'.P₁.A (Coalgebra.counit (R := k) (x : H)))
    {θ : B →ₐ[k] R} (hθ : TwoChartTorsor.Hom θ T T') {χ : P →ₐ[k] R} (hχ : χ.comp κ = θ)
    {K : TwoChartTorsor.Hom χ TP T'} (hK : (K.comp hP).maps = hθ.maps)
    (hK₀ : K.map₀.comp ψ₀ = φ₀) (hK₁ : K.map₁.comp ψ₁ = φ₁) {f : R →ₐ[k] R'}
    {U'' : TwoChartTorsor H' C R'} (h : TwoChartTorsor.Hom f U' U'') :
    IsUnit (f (χ g)) ↔ ∃ (ψ : Localization.Away g →ₐ[k] R') (h' : TwoChartTorsor.Hom ψ U U''),
      ∀ l, h'.mapPair (r.mapPair (hV.mapPair (hP.mapPair (v l)))) =
        h.mapPair (r'.mapPair (hθ.mapPair (v l))) := by
  obtain ⟨T₂, ⟨h₂⟩⟩ := T'.exists_hom f
  obtain ⟨r'', hr''⟩ := r'.exists_familyAlong_hom h₂ h
  have hv₀ : ∀ x : O.Q, r''.hom₀.toAlgHom (h₂.map₀ (φ₀ x)) =
      algebraMap k U''.P₀.A (Coalgebra.counit (R := k) (x : H)) := fun x ↦ by
    rw [← AlgHom.comp_apply, hr''.comp₀, AlgHom.comp_apply, he₀, AlgHom.commutes]
  have hv₁ : ∀ x : O.Q, r''.hom₁.toAlgHom (h₂.map₁ (φ₁ x)) =
      algebraMap k U''.P₁.A (Coalgebra.counit (R := k) (x : H)) := fun x ↦ by
    rw [← AlgHom.comp_apply, hr''.comp₁, AlgHom.comp_apply, he₁, AlgHom.commutes]
  constructor
  · intro hfu
    let ψ : Localization.Away g →ₐ[k] R' :=
      IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := f.comp χ) fun y ↦ by
        obtain ⟨y, l, rfl⟩ := y
        simpa using hfu.pow l
    obtain ⟨L, hL⟩ := hV.exists_factor (χ := ψ)
      (AlgHom.ext fun x ↦ (IsLocalization.lift_eq _ x).symm) (h₂.comp K)
    have hL₀ : ∀ x : O.Q, L.map₀ (hV.map₀ (ψ₀ x)) = h₂.map₀ (φ₀ x) := fun x ↦
      (DFunLike.congr_fun (congrArg (·.1) hL) (ψ₀ x)).trans
        (congrArg h₂.map₀ (DFunLike.congr_fun hK₀ x))
    have hL₁ : ∀ x : O.Q, L.map₁ (hV.map₁ (ψ₁ x)) = h₂.map₁ (φ₁ x) := fun x ↦
      (DFunLike.congr_fun (congrArg (·.2.1) hL) (ψ₁ x)).trans
        (congrArg h₂.map₁ (DFunLike.congr_fun hK₁ x))
    obtain ⟨h', hh'⟩ := r.exists_hom_reduction r'' hr₀ hr₁ hr hk₀ hk₁
      hk L (fun x ↦ (congrArg r''.hom₀.toAlgHom (hL₀ x)).trans (hv₀ x))
      fun x ↦ (congrArg r''.hom₁.toAlgHom (hL₁ x)).trans (hv₁ x)
    refine ⟨ψ, h', fun l ↦ ?_⟩
    rw [hh'.mapPair, hr''.mapPair, ← TwoChartTorsor.Hom.mapPair_comp hV,
      TwoChartTorsor.Hom.mapPair_congr hL, TwoChartTorsor.Hom.mapPair_comp,
      ← TwoChartTorsor.Hom.mapPair_comp hP, TwoChartTorsor.Hom.mapPair_congr hK]
  · rintro ⟨ψ, h', hh'⟩
    obtain ⟨L, hL⟩ := r.exists_hom r'' hσ hc hμ htop h'
    obtain ⟨hb, hm⟩ := hext R' T₂ _ _ ((L.comp hV).comp hP) (h₂.comp hθ) fun l ↦ by
      refine (r''.bijective_mapPair hc).1 ?_
      rw [TwoChartTorsor.Hom.mapPair_comp, TwoChartTorsor.Hom.mapPair_comp,
        TwoChartTorsor.Hom.mapPair_comp]
      exact ((hL.mapPair _).symm.trans (hh' l)).trans (hr''.mapPair _)
    obtain ⟨hp₀, hp₁⟩ := O.comp_points_eq hk₀ hk₁ (hsec.map hV) r'' hL (hφ.map h₂)
      hv₀ hv₁
    obtain ⟨ρ, -, hρ⟩ := huniv R' (f.comp θ) T₂ (h₂.comp hθ) _ _ (hφ.map h₂)
    have e : ψ.comp (IsScalarTower.toAlgHom k P (Localization.Away g)) = f.comp χ :=
      (hρ _ ⟨hb, L.comp hV, hm, (AlgHom.comp_assoc ..).trans hp₀,
        (AlgHom.comp_assoc ..).trans hp₁⟩).trans
      (hρ _ ⟨by rw [AlgHom.comp_assoc, hχ], h₂.comp K,
        TwoChartTorsor.Hom.maps_comp_congr (h₁ := K.comp hP) (h₂ := hθ) (e₁ := h₂) (e₂ := h₂)
          hK rfl, (AlgHom.comp_assoc ..).trans (congrArg h₂.map₀.comp hK₀),
        (AlgHom.comp_assoc ..).trans (congrArg h₂.map₁.comp hK₁)⟩).symm
    have hg := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map ψ
    rwa [← IsScalarTower.toAlgHom_apply k P (Localization.Away g) g, ← AlgHom.comp_apply ψ, e] at hg

include hext hsec huniv hr₀ hr₁ hr hk₀ hk₁ hσ hc hμ htop in
/-- Maps out of a universal reduction with the same images of the frame are equal. -/
theorem eq_of_mapPair_eq_reduced {U' : TwoChartTorsor H' C R}
    {ψ ψ' : Localization.Away g →ₐ[k] R} {h : TwoChartTorsor.Hom ψ U U'}
    {h' : TwoChartTorsor.Hom ψ' U U'}
    (hh : ∀ l, h.mapPair (r.mapPair (hV.mapPair (hP.mapPair (v l)))) =
      h'.mapPair (r.mapPair (hV.mapPair (hP.mapPair (v l))))) :
    ψ = ψ' ∧ h.maps = h'.maps := by
  obtain ⟨T', ⟨r'⟩⟩ := exists_familyAlong π hσ hc hμ htop U'
  obtain ⟨φ₀, φ₁, hφ₀, hφ₁, hglue, he₀, he₁⟩ := r'.exists_points O
  have hφ : O.IsFamilySection T' φ₀ φ₁ := ⟨hφ₀.isEquivariant, hφ₁.isEquivariant, hglue⟩
  obtain ⟨L, hL⟩ := r.exists_hom r' hσ hc hμ htop h
  obtain ⟨L', hL'⟩ := r.exists_hom r' hσ hc hμ htop h'
  obtain ⟨hb, hm⟩ := hext R T' _ _ ((L.comp hV).comp hP) ((L'.comp hV).comp hP)
      fun l ↦ by
    refine (r'.bijective_mapPair hc).1 ?_
    simp only [TwoChartTorsor.Hom.mapPair_comp]
    exact ((hL.mapPair _).symm.trans (hh l)).trans (hL'.mapPair _)
  obtain ⟨hp₀, hp₁⟩ := O.comp_points_eq hk₀ hk₁ (hsec.map hV) r' hL hφ he₀ he₁
  obtain ⟨hp₀', hp₁'⟩ := O.comp_points_eq hk₀ hk₁ (hsec.map hV) r' hL' hφ he₀ he₁
  obtain ⟨ρ, -, hρ⟩ := huniv R _ T' ((L.comp hV).comp hP) _ _ hφ
  have e : ψ.comp (IsScalarTower.toAlgHom k P (Localization.Away g)) =
      ψ'.comp (IsScalarTower.toAlgHom k P (Localization.Away g)) :=
    (hρ _ ⟨rfl, L.comp hV, rfl, (AlgHom.comp_assoc ..).trans hp₀,
      (AlgHom.comp_assoc ..).trans hp₁⟩).trans
    (hρ _ ⟨hb.symm, L'.comp hV, hm.symm, (AlgHom.comp_assoc ..).trans hp₀',
      (AlgHom.comp_assoc ..).trans hp₁'⟩).symm
  obtain rfl : ψ = ψ' := IsLocalization.algHom_ext (Submonoid.powers g) e
  have hLL : L.maps = L'.maps := hV.maps_eq_of_comp rfl (hP.maps_eq_of_comp rfl hm)
  obtain ⟨e₀, e₁, e₂⟩ := r.maps_eq_of_commutes r' hr₀ hr₁ hr hL hL'
    (congrArg (·.1) hLL) (congrArg (·.2.1) hLL) (congrArg (·.2.2) hLL)
  exact ⟨rfl, Prod.ext e₀ (Prod.ext e₁ e₂)⟩

end Member

include O in
/-- **A family with a determining frame has finitely many universal reductions.** -/
theorem exists_reducedFamilies (hπ : Function.Surjective π) (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {B : Type u} [CommRing B] [Algebra k B] [Algebra.FinitePresentation k B] {m : ℤ}
    {T : TwoChartTorsor H C B} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hT : Function.Surjective (T.cech c (m - 1))) (hv : T.IsFrame c m v)
    (hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (T' : TwoChartTorsor H C R)
      (ψ ψ' : B →ₐ[k] R) (h : TwoChartTorsor.Hom ψ T T') (h' : TwoChartTorsor.Hom ψ' T T'),
      (∀ j, h.mapPair (v j) = h'.mapPair (v j)) → ψ = ψ' ∧ h.maps = h'.maps) :
    ∃ (J : Type u) (_ : Finite J) (B' : J → Type u) (_ : ∀ j, CommRing (B' j))
      (_ : ∀ j, Algebra k (B' j)) (U : ∀ j, TwoChartTorsor H' C (B' j))
      (w : ∀ j, Fin a → ((U j).P₀.rows fun i l ↦ π (c i l)) ×
        (U j).P₁.rows fun i l ↦ π (c i l)),
      (∀ j, Algebra.FinitePresentation k (B' j)) ∧
      (∀ j, Function.Surjective ((U j).cech (fun i l ↦ π (c i l)) (m - 1))) ∧
      (∀ j, (U j).IsFrame (fun i l ↦ π (c i l)) m (w j)) ∧
      (∀ j, ∃ (V : TwoChartTorsor H C (B' j)) (r : FamilyAlong π V (U j)) (q : B →ₐ[k] B' j)
        (h : TwoChartTorsor.Hom q T V), ∀ l, r.mapPair (h.mapPair (v l)) = w j l) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] (T' : TwoChartTorsor H C R)
        (U' : TwoChartTorsor H' C R) (r' : FamilyAlong π T' U') (θ : B →ₐ[k] R)
        (hθ : TwoChartTorsor.Hom θ T T'),
        ∃ z : J → R, Ideal.span (Set.range z) = ⊤ ∧
          ∀ (j : J) (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
            (U'' : TwoChartTorsor H' C R') (h : TwoChartTorsor.Hom f U' U''),
            IsUnit (f (z j)) ↔ ∃ (ψ : B' j →ₐ[k] R') (h' : TwoChartTorsor.Hom ψ (U j) U''),
              ∀ l, h'.mapPair (w j l) = h.mapPair (r'.mapPair (hθ.mapPair (v l)))) ∧
      ∀ (j : J) (R : Type u) [CommRing R] [Algebra k R] (U' : TwoChartTorsor H' C R)
        (ψ ψ' : B' j →ₐ[k] R) (h : TwoChartTorsor.Hom ψ (U j) U')
        (h' : TwoChartTorsor.Hom ψ' (U j) U'),
        (∀ l, h.mapPair (w j l) = h'.mapPair (w j l)) → ψ = ψ' ∧ h.maps = h'.maps := by
  classical
  obtain ⟨P, _, _, κ, TP, hP, ψ₀, ψ₁, hκ, hsec, huniv⟩ := O.exists_universal_familySection T
  have : Algebra.FinitePresentation k P := by
    let _ : Algebra B P := κ.toRingHom.toAlgebra
    have : IsScalarTower k B P := .of_algHom κ
    have : Algebra.FinitePresentation B P := hκ
    exact Algebra.FinitePresentation.trans k B P
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  obtain ⟨s, hs, hsK⟩ := hsec.exists_pointLocus
  have hfp : ∀ g : s, Algebra.FinitePresentation k (Localization.Away (g : P)) :=
    fun _ ↦ inferInstance
  let q := fun g : s ↦ IsScalarTower.toAlgHom k P (Localization.Away (g : P))
  have hu : ∀ g : s, IsUnit (q g g) := fun g ↦ IsLocalization.Away.algebraMap_isUnit (g : P)
  choose V hV' using fun g : s ↦ TP.exists_hom (q g)
  have hV := fun g ↦ (hV' g).some
  have hpt := fun g : s ↦ hs g g.2 _ (q g) (V g) (hV g) (hu g)
  choose U r hr₀ hr₁ hr hk₀ hk₁ hk using fun g ↦
    O.exists_familyReduction hπ (hpt g).1 (hpt g).2 (hsec.map (hV g)).glue
  have hT' : Function.Surjective (T.cech c m) :=
    TwoChartTorsor.surjective_cech_mono hT (by omega)
  refine ⟨s, inferInstance, fun g ↦ Localization.Away (g : P), inferInstance, inferInstance, U,
    fun g l ↦ (r g).mapPair ((hV g).mapPair (hP.mapPair (v l))), hfp,
    fun g ↦ ((r g).surjective_cech_iff hc _).2 ((hV g).surjective_cech hc
        (hP.surjective_cech hc hT)),
    fun g ↦ ((r g).isFrame_mapPair_iff hc m _).2
      ((hV g).isFrame hc (hP.surjective_cech hc hT') (hP.isFrame hc hT' hv)),
    fun g ↦ ⟨V g, r g, _, (hV g).comp hP, fun l ↦ by rw [TwoChartTorsor.Hom.mapPair_comp]⟩,
    ?_, ?_⟩
  · intro R _ _ T' U' r' θ hθ
    obtain ⟨φ₀, φ₁, hφ₀, hφ₁, hglue, he₀, he₁⟩ := r'.exists_points O
    have hφ : O.IsFamilySection T' φ₀ φ₁ := ⟨hφ₀.isEquivariant, hφ₁.isEquivariant, hglue⟩
    obtain ⟨χ, ⟨hχ, K, hK, hK₀, hK₁⟩, -⟩ := huniv R θ T' hθ φ₀ φ₁ hφ
    refine ⟨fun g ↦ χ g, ?_, fun g R' _ _ f U'' h ↦ ?_⟩
    · by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      let _ := Ideal.Quotient.field M
      obtain ⟨T'', ⟨e⟩⟩ := T'.exists_hom (Ideal.Quotient.mkₐ k M)
      obtain ⟨y, hy, hne'⟩ := hsK (R ⧸ M) _ T'' (e.comp K)
        (by
          show O.IsPoint T''.P₀ ((e.map₀.comp K.map₀).comp ψ₀)
          rw [AlgHom.comp_assoc, hK₀]
          exact hφ₀.comp O e.hom₀)
        (by
          show O.IsPoint T''.P₁ ((e.map₁.comp K.map₁).comp ψ₁)
          rw [AlgHom.comp_assoc, hK₁]
          exact hφ₁.comp O e.hom₁)
      exact hne' (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨⟨y, hy⟩, rfl⟩)))
    exact isUnit_iff_exists_hom hext hP hsec huniv (hV g) (hr₀ g) (hr₁ g) (hr g) (hk₀ g) (hk₁ g)
      (hk g) hσ hc hμ htop r' hφ he₀ he₁ hθ hχ hK hK₀ hK₁ h
  · intro g R _ _ U' ψ ψ' h h' hh
    exact eq_of_mapPair_eq_reduced hext hP hsec huniv (hV g) (hr₀ g) (hr₁ g) (hr g) (hk₀ g)
      (hk₁ g) hσ hc hμ htop hh

end LanglandsSpectral.OrbitChart

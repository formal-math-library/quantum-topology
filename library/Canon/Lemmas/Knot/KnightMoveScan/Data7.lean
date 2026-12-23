/-
Data of the scan of the diagram with 38 crossings, part 7.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data6

/-!
# Data of the scan of the counterexample, part 7

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 22 to 23 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The pivots of step 22. -/
noncomputable def step22Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 1 18 1 1 [] [0x1b03040800044001])) (.tip (readPivot 613 310 1 1 [0xfc0800344001]
  [0x2a05f840013400820551d04041cb00fc09d36080820001f81546c101033c03f02a940236541020238007,
  0x1f8154541010e0803f02a0a8202177a80304e817e6c0bf]))) (.tip (readPivot 215 217 1 1 []
  [0x2c03040800360001]))) (.fork (.tip (readPivot 765 767 1 (-1) [] [0x2c02fc0800bf8001])) (.tip
  (readPivot 7 378 1 1 [] [0x1d030408005e4001])))) (.fork (.fork (.tip (readPivot 357 373 1 (-1) []
  [0x2802fc08005d0001])) (.tip (readPivot 729 732 1 (-1) []
  [0x3f02a94020216f007e04e9b040427f00fc0a83608081b601f8136541010360004]))) (.fork (.tip (readPivot
  273 587 1 (-1) [] [0x1040a83608086cc020813a6c1010204002])) (.tip (readPivot 191 650 1 (-1) []
  [0xfc0aa5008d9504081dc00f809d365418105e4002]))))) (.fork (.fork (.fork (.tip (readPivot 58 104 1
  (-1) [] [0x1d02fc080019c001])) (.tip (readPivot 452 457 1 (-1) []
  [0x5405fa802fcd817e540bf08001e901040aa3a08083ac01f813a541010290003]))) (.fork (.tip (readPivot 35
  38 1 (-1) [] [0x7e0541b04041a201040aa3608080d402081365410100ac003])) (.tip (readPivot 134 137 1
  (-1) [] [0x1f81506c1010b8c041026ca820213280820551d04041b600fc0aa36080812201f8154a0101022c005]))))
  (.fork (.fork (.tip (readPivot 100 569 1 (-1) [] [0xfc0aa3a08080d401f8154a0101019c002])) (.tip
  (readPivot 889 810 1 1 [] [0x4102a8a82021d5808204e95040437f00fc0aa50080819001f81507410102e8004])))
  (.fork (.tip (readPivot 284 201 1 (-1) [0x1f81545410101bc001]
  [0x1f8154a0a83021d59503040800320002])) (.tip (readPivot 753 755 1 1 [] [0x2c03040800bc8001]))))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 17 26 1 (-1) []
  [0x4102a0d82020b4808204d95040410800fc0a83a080804001f8154741010050004])) (.tip (readPivot 441 547 1
  (-1) [] []))) (.fork (.tip (readPivot 394 694 1 1 [] [0x2081507410103e0001])) (.tip (readPivot 842
  746 1 (-1) [0x1040a8546c181014c001]
  [0x5405f8100174808204da8545420109ac041027542a361008378a00c13606082546c10105e4004])))) (.fork
  (.fork (.tip (readPivot 886 662 1 (-1) [] [])) (.tip (readPivot 921 952 1 (-1)
  [0x1040a82a080813801f81546c1010138002]
  [0x2a0304d8182540c106003b7010409d546c1810bbc03f0274d825054102033c003]))) (.fork (.tip (readPivot
  684 1005 1 (-1) [0x1f81505410100a8001] [0xa818204007d801f813aa0a83021f2007e04daa505420107b0003]))
  (.tip (readPivot 248 251 1 (-1) []
  [0x208150541010ec40410274d8202168007e0551d040410500fc0aa5008081fa01f813a541010258005]))))) (.fork
  (.fork (.fork (.tip (readPivot 56 101 1 (-1) [] [0x1d02fc0800190001])) (.tip (readPivot 86 453 1
  (-1) [] [0x1d02fc0800710001]))) (.fork (.tip (readPivot 424 427 1 (-1) []
  [0xfc0aa3a08085bc0208136541010758002])) (.tip (readPivot 892 844 1 (-1) []
  [0x6201f8154741010eac03f02a8a82021bf807e04d9504042e301040a82a08085a001f8150541010994006,
  0xfc09d3608087])))) (.fork (.fork (.tip (readPivot 50 249 1 (-1) [] [0x1502fc08003e0001])) (.tip
  (readPivot 200 654 1 (-1) [] [0x20813a541010e08001]))) (.fork (.tip (readPivot 658 715 1 (-1)
  [0x20813a6c1010120001] [0x2802fce817e6c0bf06002ca01040a83a6c18103e0002])) (.tip (readPivot 80 617
  1 1 [] [0x1d030408009a0001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 226
  228 1 (-1) [] [0x2c02fc080038c001])) (.tip (readPivot 954 1031 1 1 [0x1f81506c10102cc001]
  [0x6042d901040aa507418109f003f026d41506041d100fc0aa506c18106a004102a9402365410202b0009,
  0x7e055282a0c087b201f813aa0a83021e52a0304a817e080077a01f813a6c1010bb0041027541b]))) (.tip
  (readPivot 377 692 1 1 [] []))) (.fork (.tip (readPivot 977 994 1 (-1) [] [0x2a02fc0800f84001]))
  (.tip (readPivot 172 1015 1 1 []
  [0xd201f8136541010f0003f0274a820217c00820551504041d600fc0aa50080815e0208154741010290006,
  0xfc09b2a08087])))) (.fork (.fork (.tip (readPivot 438 545 1 (-1) [] [])) (.tip (readPivot 836 958
  1 (-1) [] [0x2802fc0800ef4001]))) (.fork (.tip (readPivot 483 646 1 1 []
  [0x10409d3608085bc01f8136541010290002])) (.tip (readPivot 747 749 1 (-1) []
  [0x2c02fc0800bb0001]))))) (.fork (.fork (.fork (.tip (readPivot 359 122 1 (-1) []
  [0x2a02fc08001e4001])) (.tip (readPivot 121 124 1 (-1) []
  [0x820552804042cd00fc09d36080836601f8154541010244003]))) (.fork (.tip (readPivot 164 167 1 1 []
  [])) (.tip (readPivot 860 882 1 1 [0x7e04d9504040b000fc0a82a08080ec01f8150741010178003]
  [0x6041b300fc09b505418106c0041027541506040fd01040aa5008d9504080c800fc09d506c181022c009,
  0x36a8a83021d5807e04d9d2a0c086fe740bf3605f9502fc1800dc40410274d8250541020b3404102a9415,
  0x1f81])))) (.fork (.fork (.tip (readPivot 734 737 1 1 [] [])) (.tip (readPivot 706 986 1 1 []
  [0x2a03040800f64001]))) (.fork (.tip (readPivot 364 406 1 1 []
  [0xb201f81546c101068804102a0d82020c0808204e9b040417401040aa5008080d4020815074101019c006,
  0xfc0a82a08086])) (.tip (readPivot 485 487 1 (-1) [] [0x2c02fc0800798001])))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 236 271 1 (-1) [] [0x1b02fc0800438001])) (.tip (readPivot 741 743 1
  (-1) [] [0x2c02fc0800b98001]))) (.fork (.tip (readPivot 806 893 1 1 [0x20813a5410100a0001]
  [0x280304e8182540c1060037c01040aa3a541810de4002])) (.tip (readPivot 111 117 1 1 []
  [0x5a02081547410103c803f0274a820205b807e04d95040408601040aa3608080f20208154a010101c8007,
  0x820541b04042ca01040aa3a08083])))) (.fork (.fork (.tip (readPivot 567 41 1 1 []
  [0x1d030408000a0001])) (.tip (readPivot 175 326 1 1 []
  [0x7e04d9504043ec00fc09d2a08085f601f8154a0e83020fb807e055282a0c083d801f8154a010102d0005, 0x0])))
  (.fork (.tip (readPivot 126 132 1 1 [] [0x7e0551d040435e00fc09d2a08081f00208154a01010204003]))
  (.tip (readPivot 342 345 1 1 [0x1f81545410102d8001]
  [0x3f02a151506043ca00fc0aa5008e9504083bd00fc0aa3a54181078c04102a8d823a5410206a0004]))))) (.fork
  (.fork (.fork (.tip (readPivot 508 338 1 (-1) [] [0x1f813a54101038c001])) (.tip (readPivot 261 981
  1 (-1) [] [0x1f813a6c101033c001]))) (.fork (.tip (readPivot 43 583 1 1 []
  [0xfc0a836080874a01f81546c1010d78002])) (.tip (readPivot 676 637 1 (-1) [0x1f813a5410102d8001]
  [0x7e0551d2a0c087b201f8154a011d2a0810794540c1020027c00fc09b3a541810710004])))) (.fork (.fork (.tip
  (readPivot 384 386 1 1 [] [0x2c03040800604001])) (.tip (readPivot 607 445 1 (-1) []
  [0x2802fc08006f0001]))) (.fork (.tip (readPivot 970 979 1 1 []
  [0x1040a83a08087b801f813a5410109fc04102a94023a6c10207a4003])) (.tip (readPivot 473 479 1 (-1)
  [0x82040019e01f813a6c101014c002]
  [0x9ad5017e540c104001dc00fc0a83a6c18106f003f02a94023a6c10205e404102a940236541020308007,
  0x82055280474a82041e3808204e9b04042d6010409b3a54181])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 230 265 1 (-1) [] [0x1b02fc0800420001])) (.tip (readPivot 953 955 1
  1 [] [0x2c03040800ee8001]))) (.tip (readPivot 282 187 1 (-1) [] [0x1d02fc08002e8001]))) (.fork
  (.tip (readPivot 854 822 1 (-1) [] [0x1f8136541010dd8001])) (.tip (readPivot 54 262 1 (-1)
  [0xfc0aa3608080ee01f8154a010101d8002]
  [0x4a0a82041d58082055280474d8204166807e04daa2a0c0836ca00c13605f82000d99502fc0800414005,
  0x820551b])))) (.fork (.fork (.tip (readPivot 381 383 1 (-1) [] [0x2c02fc08005f8001])) (.tip
  (readPivot 759 761 1 1 [] [0x2c03040800be0001]))) (.fork (.tip (readPivot 328 504 1 1 []
  [0x1d030408007dc001])) (.tip (readPivot 595 463 1 (-1) [] [0x2a02fc0800738001]))))) (.fork (.fork
  (.fork (.tip (readPivot 240 44 1 (-1) [] [0x1b02fc08000ac001])) (.tip (readPivot 700 971 1 1 []
  [0x1d03040800f28001]))) (.fork (.tip (readPivot 60 65 1 (-1) [0xfc09b2a080807402081507410100c8002]
  [0x3a0c083020208154a011b2a081022201f813a6ca830203f1d02fc080010004102a8e82365410200ac007,
  0x7e0541d2a0c086ec01f81506ca83021b1807e0542a])) (.tip (readPivot 253 973 1 (-1) []
  [0x4102a0a82021da008204e9b04042d3010409b3a541810238003])))) (.fork (.fork (.tip (readPivot 382 589
  1 1 [] [0x1f8150541010dd8001])) (.tip (readPivot 397 702 1 1 []
  [0xfc09d36080859a02081507410103f4002]))) (.fork (.tip (readPivot 292 899 1 1 []
  [0x2a03040800e08001])) (.tip (readPivot 256 259 1 (-1) []
  [0x7e055280474a82040ee007e04d9d2a0c082f201f8154541010558003])))))) (.fork (.fork (.fork (.fork
  (.tip (readPivot 1053 1055 1 1 [] [0x2c03040801078001])) (.tip (readPivot 585 68 1 (-1)
  [0xfc09d3608080d80208154a01010180002]
  [0x820542a360c086cc020815474d83021af008204e9b2a0c081f001f813674a830205baa0304080010c005, 0x0])))
  (.fork (.tip (readPivot 788 858 1 1 [0x1f81506c101004c001]
  [0x6c0bf0200359010409b5054181060403f027541b060411100fc0aa506c18100ac004])) (.tip (readPivot 945
  919 1 (-1) [] [0x820551d04043b701040aa2a0808768020813a6c1010bbc003])))) (.fork (.fork (.tip
  (readPivot 988 1029 1 1 [] [0x820541d04043e401040aa506c18107b0002])) (.tip (readPivot 957 1033 1 1
  [] [0x1f8150541010f7003f02a9402021e000820541d040427f010409d3608081b602081365410102bc005]))) (.fork
  (.tip (readPivot 88 490 1 (-1) [] [0x1d02fc08007a4001])) (.tip (readPivot 826 474 1 1
  [0x1f813a6c1010264001] [0x6c0bf02001d900fc0a83a6c18106e55017e6c0c22a060833a6c1010238003])))))
  (.fork (.fork (.fork (.tip (readPivot 349 365 1 (-1) [] [0x2802fc08005b0001])) (.tip (readPivot
  178 181 1 1 [0x208136541010238001]
  [0x410274d9506042fe3605f1502f812a2a08083d8a00c13605f9502fc18002d0003]))) (.fork (.tip (readPivot
  790 863 1 1 [] [0x2a03040800d78001])) (.tip (readPivot 948 1041 1 1 []
  [0x8204e9b04a0a820413580820541d2a0c083b801f81506c11d2a08103780208154a01010558004])))) (.fork
  (.fork (.tip (readPivot 270 577 1 (-1) [] [0xfc0aa50080822201f81547410100ac002])) (.tip (readPivot
  391 622 1 1 [] [0x3f02a0a82021bf80820541b04042cd00fc09d3608081fa020813a5410102e8004]))) (.fork
  (.tip (readPivot 775 784 1 (-1) [] [0x2802fc0800c3c001])) (.tip (readPivot 698 968 1 1 []
  [0x1d03040800f1c001]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 13 24 1 1 []
  [0x1b0304080005c001])) (.tip (readPivot 432 523 1 (-1) [] [0x208150741010b4c001]))) (.fork (.tip
  (readPivot 304 165 1 (-1) [] [0x1d02fc0800290001])) (.tip (readPivot 462 468 1 1 []
  [0x820551b04043d901040aa5008083a202081365410106a0003])))) (.fork (.fork (.tip (readPivot 708 989 1
  1 [] [0x2803040800f70001])) (.tip (readPivot 862 865 1 (-1) []
  [0x820551b04041b600fc09b2a080819001f813a6c1010244003]))) (.fork (.tip (readPivot 656 422 1 1
  [0x1f8154741010120001] [0xa00c102001a500fc0aa507418103e0002])) (.tip (readPivot 895 672 1 (-1) []
  [0x1040aa5008087040208154541010bbc03f026ca820217300820541504042d301040a836541810238006,
  0x7e04e9b04043b4]))))) (.fork (.fork (.fork (.tip (readPivot 492 541 1 (-1) [] [])) (.tip
  (readPivot 183 189 1 (-1) [] [0xfc0aa3a080819001f8154a010102e8002]))) (.fork (.tip (readPivot 369
  408 1 1 [] [0x3f02a0a82021b180820551d04041a200fc0aa3608082e802081506c10101bc004])) (.tip
  (readPivot 917 257 1 (-1) [0x1040aa3a08081a60208150541010328002]
  [0x820542a2a0c08768020813a6c1282a08105dea00c10200100010409d546c181033c004])))) (.fork (.fork (.tip
  (readPivot 933 1007 1 1 [] [])) (.tip (readPivot 967 927 1 1 []
  [0x820551d04043d901040aa500808794020813a6c1010710003]))) (.fork (.tip (readPivot 421 513 1 (-1) []
  [0xfc09d36080859a02081506c10106c0002])) (.tip (readPivot 486 324 1 (-1) []
  [0x7e04e9b04042e900f809b54541810738002])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 802 887
  1 1 [] [0x2803040800dd8001])) (.tip (readPivot 960 963 1 1 []
  [0x8204e9b04042fe00f809b545418107b0002]))) (.fork (.tip (readPivot 939 1017 1 1 [] [])) (.tip
  (readPivot 820 343 1 1 [] [0x2a03040800558001])))) (.fork (.fork (.tip (readPivot 32 46 1 1 []
  [0x2081506c10105c4041026ca8202087008204e9b040406401040aa3a08080460208154a0101005c005])) (.tip
  (readPivot 682 1002 1 (-1) [0xfc0aa3a08080ca01f81545410100dc002]
  [0x21ee00820542a3a0c084fe02081367551508041e9010409b5454181075804102a8e8236541020290007,
  0x150182740c12a06083001f4807c04eaa2a0c087c20208150a8a83]))) (.fork (.tip (readPivot 205 208 1 1 []
  [0x150304080033c001])) (.tip (readPivot 171 173 1 (-1) [] [0x2c02fc08002b0001]))))) (.fork (.fork
  (.fork (.tip (readPivot 90 493 1 (-1) [] [0x2a02fc08007b0001])) (.tip (readPivot 390 392 1 (-1) []
  [0x2c02fc080061c001]))) (.fork (.tip (readPivot 129 599 1 (-1) [] [0x20813a6c101022c001])) (.tip
  (readPivot 936 1009 1 1 [] [0x820551504043b7010409d3608085cc02081506c10106e4003])))) (.fork (.fork
  (.tip (readPivot 668 198 1 (-1) [] [0x1d02fc0800314001])) (.tip (readPivot 760 322 1 (-1) []
  [0x1f813a6c101106c03f026ca820217f00820552804042fb00f80aa2a08083e201f813a5410102d0005]))) (.fork
  (.tip (readPivot 67 70 1 (-1) [] [0x1f8154a0101022c001])) (.tip (readPivot 881 884 1 1
  [0x1040800378001]
  [0x10409d3608085cc01f8154a0101079803f02a0e82020ec807e05528040409b010409d506c1810238007,
  0x4102a8a82021db808204e9504043b4]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 3 21 1 1 [] [0x1b03040800050001])) (.tip (readPivot 616 312 1 1 []
  [0x1f813a6c1010f1c03f02a94020213580820551d04041ce010409b2a08082f201f813a541010308005]))) (.tip
  (readPivot 280 184 1 (-1) [0x1f81507410100a0001]
  [0x7e04ea82a0c086f801f8150a8e83021bca8030408002dc003]))) (.fork (.tip (readPivot 800 146 1 1 []
  [0x2a03040800244001])) (.tip (readPivot 48 243 1 (-1) [0x1f81506c101008c001]
  [0x506ca83021d2807e0551d04a0d8204165280304d8182080035a0208150a8d83020d29502fc08003c8005,
  0x2081])))) (.fork (.fork (.tip (readPivot 361 404 1 1 []
  [0x3f02a0a82021ab008204e9b040417101040aa3a08082d80208150741010190004])) (.tip (readPivot 750 752 1
  (-1) [] [0x2c02fc0800bbc001]))) (.fork (.tip (readPivot 318 498 1 (-1) [0x208154741010094001]
  [0x15017e740bf2a05f83000f8a802fce817e6c0bf2a05f84547410107b0002])) (.tip (readPivot 244 246 1 1 []
  [0x2c030408003d4001]))))) (.fork (.fork (.fork (.tip (readPivot 238 274 1 (-1) []
  [0x1b02fc0800444001])) (.tip (readPivot 639 402 1 (-1) []
  [0xfc0a83a08087d8020813a541010f9004102a9402365410207dc003]))) (.fork (.tip (readPivot 40 573 1
  (-1) [] [])) (.tip (readPivot 245 624 1 (-1) []
  [0x8205515040438201040a82a08085de02081546c101033c003])))) (.fork (.fork (.tip (readPivot 222 225 1
  1 [0x1f813654101009c001] [0x3606115030812a2a08083e8a00c13605f9502fc1800380002])) (.tip (readPivot
  82 620 1 1 [] [0x1d030408009ac001]))) (.fork (.tip (readPivot 288 724 1 1 []
  [0x1503040800b4c001])) (.tip (readPivot 941 943 1 (-1) [] [0x2c02fc0800eb8001])))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 232 268 1 (-1) [] [0x1b02fc080042c001])) (.tip (readPivot 489 92 1
  1 [] [0x10409d2a08083ee01f81547410107b0002]))) (.fork (.tip (readPivot 431 433 1 1 []
  [0x2c030408006c0001])) (.tip (readPivot 942 1011 1 (-1) [] [0xf80a8365418106f0001])))) (.fork
  (.fork (.tip (readPivot 929 997 1 1 [] [0x1503040800f90001])) (.tip (readPivot 923 961 1 (-1)
  [0x208154741010190001]
  [0xe81820400780020813aa8d830216f007c04d9d545420107a403f02a8e8236541020290004]))) (.fork (.tip
  (readPivot 938 940 1 1 [] [0x2c03040800eac001])) (.tip (readPivot 824 879 1 1 [0x1040800354001]
  [0x1d03040800db8001]))))) (.fork (.fork (.fork (.tip (readPivot 219 769 1 1 [] [])) (.tip
  (readPivot 139 298 1 1 [] []))) (.fork (.tip (readPivot 579 140 1 1 [] [0x1d0304080022c001]))
  (.tip (readPivot 911 937 1 (-1) [0xfc0aa50080814c01f81505410101d8002]
  [0x6c003f02a9415060410501040aa5008d9504080c800fc0aa5074181025804102a94023a6c1020244009,
  0x82540c106003a8010409d360941504082cd00fc0aa506c18106d804102a941506041b300fc09b5054181,
  0x2a0305401])))) (.fork (.fork (.tip (readPivot 103 571 1 (-1) [] [0x208154a010100a0001])) (.tip
  (readPivot 294 484 1 (-1) [] [0x1d02fc080078c001]))) (.fork (.tip (readPivot 738 740 1 1 []
  [0x2c03040800b8c001])) (.tip (readPivot 169 1013 1 1 [0x1f8154541010318001]
  [0x365410209f003f02a151506041d101040aa365418106a003f027551506040d5500609b02fc10002b0006,
  0x3f02a940236541020ef403f02a8e82]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 347 362 1 (-1) [] [0x2802fc08005a4001])) (.tip (readPivot 209 211 1 1 []
  [0x2c03040800348001]))) (.tip (readPivot 428 430 1 (-1) [] [0x2c02fc08006b4001]))) (.fork (.tip
  (readPivot 276 127 1 (-1) [0x20813a6c10100e8001]
  [0x1f8154a011d3608102226c0c1020007e00fc0aa3a6c18100ac003])) (.tip (readPivot 296 448 1 (-1)
  [0xfc0aa5008081320208154741010090002]
  [0x15017e740bf3605f83000dfa802fce81826c0c12a0608454a01010238002])))) (.fork (.fork (.tip
  (readPivot 470 535 1 (-1) [] [0x15017ea00bf3605f9502fc20007b0001])) (.tip (readPivot 857 830 1
  (-1) [] [0x2081546c1010e9403f026ca82021bc807e04e9b040436601040aa5008086bc01f8150741010204005])))
  (.fork (.tip (readPivot 636 644 1 (-1) [] [0x10409d2a08087c201f8136541010290002])) (.tip
  (readPivot 878 601 1 (-1) [] [0x20813a6c10106fc001]))))) (.fork (.fork (.fork (.tip (readPivot 416
  419 1 1 [] [0x2803040800688001])) (.tip (readPivot 174 176 1 1 [] [0x2c030408002bc001]))) (.fork
  (.tip (readPivot 355 112 1 1 [0x3f0200052010409b2a080807401f81507410100c8003]
  [0x46ca8204088808204e9b2a0c080fc6c0c1020006f3a0609b02fc100010003f02a8e82365410200ac008,
  0x20815074a83021bb00820541b2a0c086c60208150a8e83020c0807e05528])) (.tip (readPivot 905 151 1 (-1)
  [] [0x1d02fc0800258001])))) (.fork (.fork (.tip (readPivot 804 890 1 1 [] [0x2803040800de4001]))
  (.tip (readPivot 947 949 1 (-1) [] [0x2c02fc0800ed0001]))) (.fork (.tip (readPivot 375 718 1 (-1)
  [] [0x2802fc0800b34001])) (.tip (readPivot 666 195 1 (-1) [] [0x1d02fc0800308001])))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 503 96 1 1 [] [])) (.tip (readPivot 867 838 1 (-1) []
  [0x3f02a8e82021d2807e04d95040437c01040aa3608086cc0208150541010b28004]))) (.fork (.tip (readPivot
  915 946 1 (-1) [] [0x2802fc0800ec4001])) (.tip (readPivot 203 721 1 (-1) [0x1f81547410101dc001]
  [0x56a80bf3a05f9502fc1800b4003f02a8e82365410206d803f02a8e9b06041b301040a8547418106c0005,
  0x208154741282a08107])))) (.fork (.fork (.tip (readPivot 332 501 1 (-1) [0x208154741010058001]
  [0xa80bf3a05f9502fc18007d0001])) (.tip (readPivot 396 398 1 (-1) [] [0x2c02fc0800634001]))) (.fork
  (.tip (readPivot 180 539 1 (-1) [] [0x20813a541010380001])) (.tip (readPivot 150 153 1 1
  [0x1040800394001]
  [0x2a9402020ec808204e9b04041bf010409d2a0808200020815474101026c03f02a94023a6c1020238005, 0x41])))))
  (.fork (.fork (.fork (.tip (readPivot 786 855 1 1 [0x1f81506c101002c001]
  [0x6c0bf020035600fc09d506c181043803f02a8e82506c102042c003])) (.tip (readPivot 372 410 1 1 []
  [0x1f8150541010d9804102a8d8202165007e04e9b04041a501040aa5008080f202081506c10101c8005]))) (.fork
  (.tip (readPivot 62 115 1 (-1) [0x20815074101011c001] [0x1f815074a83021bc9d02fc08001c8002])) (.tip
  (readPivot 875 907 1 (-1) []
  [0x20813a541010ec403f02a8e82021d4007e0551d0404371010409d3608085c601f8150741010258005])))) (.fork
  (.fork (.tip (readPivot 464 466 1 (-1) [] [0x2c02fc0800744001])) (.tip (readPivot 728 730 1 (-1)
  [] [0x2c02fc0800b64001]))) (.fork (.tip (readPivot 52 254 1 (-1) [0x2081507410101d8001]
  [0x7e04ea8360c0859a020815074d83020d81502fc08003f4003])) (.tip (readPivot 664 192 1 (-1)
  [0x21013a5410103e0001] [0x1d02fc08002fc001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 11 33 1 1 [] [0x1b03040800080001])) (.tip (readPivot 812 170 1 (-1)
  [0xfc0aa3a08081c001f815454101035c002]
  [0x20de008404eaa365420105e540182740bf3605f9502fc22a3a0808184a80c13a06095030418002a4007,
  0xf409b3aa8a84021e380820542a3a0cd9504081dc500609b02fca817c0d51504041ce00fc0a8546ca84]))) (.tip
  (readPivot 367 436 1 1 [0xfc0aa3608080de01f8154741010144002]
  [0x1f81546c1282a0810756740bf02001b301040aa36541810320003]))) (.fork (.tip (readPivot 901 934 1
  (-1) [0x1f815054101008c001] [0x1503040800e94001])) (.tip (readPivot 114 119 1 (-1)
  [0x10408002e8001]
  [0x1f8150541010dfc04102a0d820216680820541d04041b000fc09d3608081fa01f813654101022c005])))) (.fork
  (.fork (.tip (readPivot 418 511 1 (-1) [] [])) (.tip (readPivot 794 135 1 (-1)
  [0x1f81506c1010234041020008a00fc09d3608080d80208154a01010180004]
  [0x40c3808204e9b2a0c081f001f813674a830205baa02fce817e6c0bf0600086540609b0304100010c009,
  0x547412836081074a0208136a0a83021be00820551d360c086bc01f81506ca8302165007e05528046ca82, 0x2081])))
  (.fork (.tip (readPivot 393 395 1 1 [] [0x2c03040800628001])) (.tip (readPivot 630 460 1 (-1)
  [0x820551504040b800fc0aa36080813801f8150541010138003]
  [0x5474a83021c100820551d04a0a8204177aa02fc080072c041027551b060410001040aa3a6c181033c005,
  0x2081]))))) (.fork (.fork (.fork (.tip (readPivot 267 581 1 (-1) []
  [0x1040a83a08082220208154a010100ac002])) (.tip (readPivot 64 561 1 (-1) []
  [0x2081547410106b403f0274a820205b808205528040407200fc09b2a080808601f813a6c10100a0005]))) (.fork
  (.tip (readPivot 142 300 1 1 [] [])) (.tip (readPivot 435 525 1 (-1) []
  [0xfc0a82a080876e020813a6c101033c002])))) (.fork (.fork (.tip (readPivot 465 533 1 1 []
  [0x1040a83608087b80208154a01010758002])) (.tip (readPivot 444 549 1 (-1) []
  [0x7e0541b04043bd00fc09b2a08083a20208154a010106a0003]))) (.fork (.tip (readPivot 330 509 1 1
  [0xfc0aa2a080802c01f8154741010034002] [0x2a02fce817e540bf06001fc010809d545418107d0002])) (.tip
  (readPivot 725 727 1 1 [] [0x2c03040800b58001])))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  264 575 1 (-1) [] [0x20815474101042c001])) (.tip (readPivot 609 425 1 (-1) [0x1f8154741010210001]
  [0x1d030408006a0001]))) (.fork (.tip (readPivot 792 868 1 1 [] [0x2803040800d8c001])) (.tip
  (readPivot 72 614 1 (-1) [0x2081547410101bc001]
  [0x820551d04a0a82041d59d02fc080099404102a8e9b060410500fc0aa3a541810320004])))) (.fork (.fork (.tip
  (readPivot 218 220 1 1 [] [0x2c0304080036c001])) (.tip (readPivot 1004 519 1 1 []
  [0x20813a54101107804102a9402365410207f0002]))) (.fork (.tip (readPivot 106 109 1 1 []
  [0x4102a8a82021af007e0552804041a500fc09d3608080f201f81547410100a0004])) (.tip (readPivot 909 156 1
  1 [0x1040aa3a08081ca020815454101034c002]
  [0x50a8e83020ec808204daa2a0c08396020813aa8d83020df808204e9b04a8a8204067aa0304080026c006,
  0x7e055282a0c0876e02081]))))) (.fork (.fork (.fork (.tip (readPivot 353 370 1 (-1) []
  [0x2802fc08005c4001])) (.tip (readPivot 194 652 1 (-1) []
  [0x10409d2a08083880208154a01010314002]))) (.fork (.tip (readPivot 798 871 1 1 []
  [0x2803040800d98001])) (.tip (readPivot 213 495 1 1 [0x1040800240001]
  [0x217c008204d9504042de5405fa802fcd817e540bf08001e901040aa3a08083ac01f8154a01010360006,
  0x1f813a6c1010f8403f02a8a82])))) (.fork (.fork (.tip (readPivot 278 130 1 (-1) []
  [0x1d02fc0800204001])) (.tip (readPivot 476 481 1 (-1) []
  [0x410274a82021e500820541d04043bd01040aa5008083c60208136541010314004]))) (.fork (.tip (readPivot
  808 896 1 1 [] [0x2803040800dfc001])) (.tip (readPivot 155 158 1 (-1) [0x10408003d8001]
  [0x2a0c0839c0208150a8d83020de008204eaa360c082f2020813a54101055803f02a8e8236541020308008,
  0x3e027551506043c700fc09d3608085d20208150a8e83020ee007e04daa]))))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 15 36 1 1 [] [0x1b0304080008c001])) (.tip (readPivot 437 439 1 1 []
  [0x2c030408006d8001]))) (.fork (.tip (readPivot 385 591 1 1 [] [0x1f8150541010de4001])) (.tip
  (readPivot 619 314 1 1 []
  [0x3f0274d82021e500820541d04041d100fc0aa50080838801f813a541010314004])))) (.fork (.fork (.tip
  (readPivot 766 771 1 (-1) [] [])) (.tip (readPivot 874 876 1 (-1) [] [0x2c02fc0800dac001])))
  (.fork (.tip (readPivot 678 640 1 (-1) [] [0x1d02fc08009fc001])) (.tip (readPivot 898 773 1 (-1)
  [] [0x3f026ca8202174807e0551b2a0c082f2020813a6c1010558003]))))) (.fork (.fork (.fork (.tip
  (readPivot 1049 1052 1 1 [] [0x280304080106c001])) (.tip (readPivot 387 389 1 1 []
  [0x2c03040800610001]))) (.fork (.tip (readPivot 412 735 1 1 [] [0x1b03040800b78001])) (.tip
  (readPivot 459 527 1 1 [] [0x4102a9402365410206f0001])))) (.fork (.fork (.tip (readPivot 985 1027
  1 1 [] [0xfc0aa5008087b801f81546c1010758002])) (.tip (readPivot 145 148 1 1 []
  [0x7e04d95040438200fc0aa5008085cc01f815454101033c003]))) (.fork (.tip (readPivot 429 521 1 (-1) []
  [0xfc0a82a080875601f8154a010106c0002])) (.tip (readPivot 951 1023 1 1 []
  [0x20813a6c1010c3c03f02a8d825054102073804102a0d82545410206f0003])))))) (.fork (.fork (.fork (.fork
  (.tip (readPivot 20 28 1 (-1) [] [0x8204d95040410b00fc0aa50080804601f815074101005c003])) (.tip
  (readPivot 1001 1037 1 1 []
  [0x410274a820220d80820552804043ec00fc0aa3a08d9504081f7010409b545418107b0004]))) (.fork (.tip
  (readPivot 23 30 1 (-1) [] [0x820541b0404174010409b2a0808222020813a6c101019c003])) (.tip
  (readPivot 828 477 1 1 [0x1f813a6c101014c001]
  [0x7e04d9d2a0c084d66c0bf02001dc00fc0a83a6c18106f003f02a94023a6c10205e4004])))) (.fork (.fork (.tip
  (readPivot 76 471 1 (-1) [] [0x2a02fc0800758001])) (.tip (readPivot 870 840 1 (-1) []
  [0x1f8136541010dfc03f02a8d820217180820541504042cd00fc0aa50080812201f81506c101022c005]))) (.fork
  (.tip (readPivot 242 593 1 1 [] [0x208150541010eac001])) (.tip (readPivot 212 214 1 (-1) []
  [0x2c02fc0800354001]))))) (.fork (.fork (.fork (.tip (readPivot 351 107 1 1 []
  [0x2a030408001a8001])) (.tip (readPivot 440 442 1 (-1) [] [0x2c02fc08006e4001]))) (.fork (.tip
  (readPivot 186 648 1 (-1) [] [])) (.tip (readPivot 388 611 1 1 []
  [0xf802081506c1010b2804102a9402020c3807e04e9b04040f800fc0aa3a08081e4020813a5410102dc006,
  0xfc0a82a08086])))) (.fork (.fork (.tip (readPivot 762 764 1 (-1) [] [0x2c02fc0800bec001])) (.tip
  (readPivot 5 143 1 (-1) [] [0x1d02fc0800238001]))) (.fork (.tip (readPivot 197 78 1 1 []
  [0x10409b2a08084fe0208154a011d2a08103d20208154a01010290003])) (.tip (readPivot 756 758 1 (-1) []
  [0x2c02fc0800bd4001]))))))))))

/-- The step that scans crossing 22. -/
noncomputable def step22 : Step where
  points := [14, 45]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b5ab0704])) (.tip ([0x2a5ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x2a5ab0704]))))) (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip
    ([0x285ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip
    ([0x285ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x285ab0704]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.fork
    (.tip ([0x285ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x1d5ab0704])) (.tip
    ([0x2a5ab0704]))) (.tip ([0x285ab0704])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2a5ab0704]))))
    (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.tip ([0x285ab0704])))) (.fork
    (.fork (.fork (.tip ([0x2a5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2a5ab0704]))) (.tip
    ([0x285ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704])))
    (.fork (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x2a5ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork
    (.tip ([0x2a5ab0704])) (.tip ([0x2c5ab0704]))) (.tip ([0x285ab0704]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x2a5ab0704]))) (.fork (.tip
    ([0x285ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))))) (.fork (.fork (.fork
    (.tip ([0x1d5ab0704])) (.tip ([0x1d5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x2a5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x1d5ab0704]))) (.tip
    ([0x1b5ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab0704])) (.tip ([0x2a5ab0704])))
    (.fork (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x155ab0704]))
    (.tip ([0x285ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork (.tip ([0x285ab0704]))
    (.tip ([0x2a5ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x2a5ab0704])))) (.fork (.fork
    (.tip ([0x2a5ab0704])) (.tip ([0x2c5ab0704]))) (.tip ([0x1d5ab0704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x155ab0704])) (.tip
    ([0x155ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.fork (.tip ([0x2a5ab0704])) (.tip ([0x285ab0704]))) (.fork
    (.tip ([0x155ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))) (.tip ([0x2a5ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704])) (.tip ([0x2c5ab0704]))) (.tip
    ([0x2a5ab0704])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x155ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))))) (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704])) (.tip
    ([0x2a5ab0704]))) (.tip ([0x155ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x155ab0704])))) (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x2c5ab0704])))) (.fork (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x2a5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2a5ab0704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x2a5ab0704]))) (.fork (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x2c5ab0704])))) (.fork (.fork (.fork (.tip
    ([0x285ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x155ab0704])) (.tip ([0x285ab0704]))))
    (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x285ab0704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x155ab0704])))) (.fork (.fork (.tip
    ([0x1b5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x285ab0704]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip
    ([0x1d5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))))) (.fork (.fork (.fork (.tip ([0x1d5ab0704])) (.tip
    ([0x2a5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x1d5ab0704]))) (.tip ([0x1b5ab0704]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x155ab0704])) (.tip ([0x2a5ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x285ab0704])))) (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x2a5ab0704])))) (.fork (.fork (.tip ([0x155ab0704])) (.tip
    ([0x2c5ab0704]))) (.tip ([0x285ab0704])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))))
    (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x2c5ab0704])))) (.fork
    (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x1d5ab0704]))) (.fork (.tip ([0x1b5ab0704])) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x285ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a5ab0704])) (.tip ([0x1d5ab0704])))
    (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704]))
    (.tip ([0x2a5ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork
    (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x285ab0704]))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab0704])) (.tip ([0x285ab0704]))) (.fork
    (.tip ([0x155ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))))) (.fork (.fork (.fork
    (.tip ([0x2a5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2a5ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704])))
    (.fork (.tip ([0x2c5ab0704])) (.tip ([0x155ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x285ab0704]))) (.tip ([0x2a5ab0704])))) (.fork (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork
    (.tip ([0x1d5ab0704])) (.tip ([0x2a5ab0704]))) (.tip ([0x285ab0704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.fork (.tip ([0x2a5ab0704])) (.tip ([0x285ab0704]))) (.fork
    (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))) (.tip ([0x2a5ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork
    (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x2c5ab0704]))) (.tip
    ([0x285ab0704]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab0704])) (.tip
    ([0x285ab0704]))) (.fork (.tip ([0x155ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip
    ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))))
    (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x1d5ab0704]))) (.tip ([0x1b5ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork
    (.tip ([0x155ab0704])) (.tip ([0x1b5ab0704]))) (.tip ([0x1b5ab0704])))) (.fork (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x155ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x1d5ab0704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x155ab0704])) (.tip
    ([0x285ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x285ab0704])))) (.fork (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip ([0x155ab0704])) (.tip ([0x285ab0704]))))
    (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2a5ab0704]))) (.tip ([0x285ab0704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x1d5ab0704]))) (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))) (.tip ([0x285ab0704])))) (.fork (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip
    ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.tip ([0x2a5ab0704])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip
    ([0x155ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x2a5ab0704]))))) (.fork (.fork (.fork
    (.tip ([0x1d5ab0704])) (.tip ([0x1d5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2a5ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab0704])) (.tip ([0x2a5ab0704])))
    (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704]))
    (.tip ([0x2a5ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork (.tip ([0x285ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2a5ab0704])))) (.fork (.fork
    (.tip ([0x1d5ab0704])) (.tip ([0x2c5ab0704]))) (.tip ([0x285ab0704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155ab0704])) (.tip ([0x2a5ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2c5ab0704])))) (.fork (.fork (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2a5ab0704]))) (.fork
    (.tip ([0x155ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))) (.tip ([0x285ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab0704]))
    (.tip ([0x285ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork
    (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork
    (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x155ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704])) (.tip ([0x2c5ab0704]))) (.tip
    ([0x285ab0704]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip
    ([0x2a5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704])))))
    (.fork (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x285ab0704]))) (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x285ab0704])) (.tip
    ([0x285ab0704]))) (.tip ([0x285ab0704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab0704]))
    (.tip ([0x2a5ab0704]))) (.fork (.tip ([0x1b5ab0704])) (.tip ([0x2c5ab0704])))) (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x285ab0704])))) (.fork (.fork (.fork
    (.tip ([0x2c5ab0704])) (.tip ([0x2c5ab0704]))) (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704])))) (.fork (.fork (.tip ([0x285ab0704])) (.tip ([0x285ab0704]))) (.tip
    ([0x2a5ab0704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ab0704])) (.tip
    ([0x285ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2a5ab0704])))) (.fork (.fork (.tip
    ([0x285ab0704])) (.tip ([0x2a5ab0704]))) (.tip ([0x2c5ab0704])))) (.fork (.fork (.fork (.tip
    ([0x2c5ab0704])) (.tip ([0x1d5ab0704]))) (.fork (.tip ([0x285ab0704])) (.tip ([0x2c5ab0704]))))
    (.fork (.fork (.tip ([0x2c5ab0704])) (.tip ([0x285ab0704]))) (.tip ([0x1d5ab0704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1d5ab0704])) (.tip ([0x1d5ab0704]))) (.fork (.tip
    ([0x285ab0704])) (.tip ([0x285ab0704])))) (.fork (.fork (.tip ([0x1b5ab0704])) (.tip
    ([0x2a5ab0704]))) (.tip ([0x155ab0704])))) (.fork (.fork (.fork (.tip ([0x285ab0704])) (.tip
    ([0x2c5ab0704]))) (.fork (.tip ([0x2a5ab0704])) (.tip ([0x2a5ab0704])))) (.fork (.fork (.tip
    ([0x285ab0704])) (.tip ([0x2c5ab0704]))) (.tip ([0x285ab0704])))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x2a5ab4704]))) (.fork
    (.tip ([0x2a5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2a5ab4704]))))) (.fork (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x285ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))
    (.fork (.tip ([0x2a5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704]))
    (.tip ([0x2d5ab4704]))) (.tip ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip ([0x285ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork
    (.tip ([0x1d5ab4704])) (.tip ([0x2a5ab4704]))) (.tip ([0x285ab4704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip
    ([0x2a5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704]))) (.tip
    ([0x285ab4704])))) (.fork (.fork (.fork (.tip ([0x2a5ab4704])) (.tip ([0x285ab4704]))) (.fork
    (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x2a5ab4704]))) (.tip ([0x285ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x2a5ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2d5ab4704]))) (.tip
    ([0x285ab4704]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x285ab4704])) (.tip
    ([0x2a5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704])))))
    (.fork (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x2a5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x1d5ab4704]))) (.tip ([0x1b5ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab4704]))
    (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x155ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip
    ([0x2a5ab4704])))) (.fork (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2d5ab4704]))) (.tip
    ([0x1d5ab4704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x155ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x155ab4704])) (.tip ([0x155ab4704])))) (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip
    ([0x2a5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x155ab4704])) (.tip ([0x2d5ab4704]))))
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x2a5ab4704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip
    ([0x2a5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x1b5ab4704])) (.tip ([0x2d5ab4704]))) (.tip ([0x2a5ab4704])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip
    ([0x155ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))))) (.fork (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x2a5ab4704]))) (.tip
    ([0x155ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704])))
    (.fork (.tip ([0x285ab4704])) (.tip ([0x155ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704]))
    (.tip ([0x285ab4704]))) (.tip ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip ([0x2d5ab4704]))
    (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork
    (.tip ([0x1d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x2a5ab4704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x1d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.fork
    (.tip ([0x155ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip
    ([0x285ab4704]))) (.tip ([0x285ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x155ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x285ab4704]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x1d5ab4704])))) (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704])))))
    (.fork (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x2a5ab4704]))) (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x1d5ab4704]))) (.tip ([0x1b5ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab4704]))
    (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x285ab4704])))) (.fork (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x2a5ab4704])))) (.fork (.fork (.tip ([0x155ab4704])) (.tip ([0x2d5ab4704]))) (.tip
    ([0x285ab4704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip ([0x1b5ab4704])) (.tip ([0x2d5ab4704]))))
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x285ab4704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2a5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip
    ([0x2a5ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x1d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x285ab4704]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip
    ([0x155ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))))) (.fork (.fork (.fork
    (.tip ([0x2a5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip
    ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x2a5ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704])))
    (.fork (.tip ([0x2d5ab4704])) (.tip ([0x155ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704]))
    (.tip ([0x285ab4704]))) (.tip ([0x2a5ab4704])))) (.fork (.fork (.fork (.tip ([0x2d5ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork
    (.tip ([0x1d5ab4704])) (.tip ([0x2a5ab4704]))) (.tip ([0x285ab4704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip ([0x2a5ab4704])) (.tip ([0x285ab4704]))) (.fork
    (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.tip ([0x2a5ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x2d5ab4704]))) (.tip
    ([0x285ab4704]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x155ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704])))))
    (.fork (.fork (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x1d5ab4704]))) (.tip ([0x1b5ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x155ab4704])) (.tip ([0x1b5ab4704]))) (.tip ([0x1b5ab4704])))) (.fork (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x155ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x1d5ab4704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x155ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x285ab4704])))) (.fork (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip ([0x155ab4704])) (.tip ([0x285ab4704]))))
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2a5ab4704]))) (.tip ([0x285ab4704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.tip ([0x285ab4704])))) (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.tip ([0x2a5ab4704])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip
    ([0x155ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x2a5ab4704]))))) (.fork (.fork (.fork
    (.tip ([0x1d5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x2a5ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab4704])) (.tip ([0x2a5ab4704])))
    (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704]))
    (.tip ([0x2a5ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork (.tip ([0x285ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2a5ab4704])))) (.fork (.fork
    (.tip ([0x1d5ab4704])) (.tip ([0x2d5ab4704]))) (.tip ([0x285ab4704])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155ab4704])) (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2a5ab4704]))) (.fork
    (.tip ([0x155ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.tip ([0x285ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d5ab4704]))
    (.tip ([0x285ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork
    (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x155ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip ([0x2d5ab4704]))) (.tip
    ([0x285ab4704]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip
    ([0x2a5ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704])))))
    (.fork (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x285ab4704]))) (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip
    ([0x285ab4704]))) (.tip ([0x285ab4704]))))) (.fork (.fork (.fork (.fork (.tip ([0x155ab4704]))
    (.tip ([0x2a5ab4704]))) (.fork (.tip ([0x1b5ab4704])) (.tip ([0x2d5ab4704])))) (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x285ab4704])))) (.fork (.fork (.fork
    (.tip ([0x2d5ab4704])) (.tip ([0x2d5ab4704]))) (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704])))) (.fork (.fork (.tip ([0x285ab4704])) (.tip ([0x285ab4704]))) (.tip
    ([0x2a5ab4704])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d5ab4704])) (.tip
    ([0x285ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2a5ab4704])))) (.fork (.fork (.tip
    ([0x285ab4704])) (.tip ([0x2a5ab4704]))) (.tip ([0x2d5ab4704])))) (.fork (.fork (.fork (.tip
    ([0x2d5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip ([0x285ab4704])) (.tip ([0x2d5ab4704]))))
    (.fork (.fork (.tip ([0x2d5ab4704])) (.tip ([0x285ab4704]))) (.tip ([0x1d5ab4704]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1d5ab4704])) (.tip ([0x1d5ab4704]))) (.fork (.tip
    ([0x285ab4704])) (.tip ([0x285ab4704])))) (.fork (.fork (.tip ([0x1b5ab4704])) (.tip
    ([0x2a5ab4704]))) (.tip ([0x155ab4704])))) (.fork (.fork (.fork (.tip ([0x285ab4704])) (.tip
    ([0x2d5ab4704]))) (.fork (.tip ([0x2a5ab4704])) (.tip ([0x2a5ab4704])))) (.fork (.fork (.tip
    ([0x285ab4704])) (.tip ([0x2d5ab4704]))) (.tip ([0x285ab4704]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 600)) (.fork (.tip 307) (.tip 888))) (.fork (.fork (.tip 149) (.tip 741)) (.fork (.tip
    458) (.tip 1038)))) (.fork (.fork (.fork (.tip 73) (.tip 669)) (.fork (.tip 376) (.tip 966)))
    (.fork (.fork (.tip 233) (.tip 815)) (.tip 536)))) (.fork (.fork (.fork (.fork (.tip 37) (.tip
    635)) (.fork (.tip 339) (.tip 924))) (.fork (.fork (.tip 190) (.tip 782)) (.tip 502))) (.fork
    (.fork (.fork (.tip 108) (.tip 701)) (.fork (.tip 415) (.tip 1006))) (.fork (.fork (.tip 275)
    (.tip 847)) (.tip 568))))) (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 618)) (.fork (.tip
    323) (.tip 908))) (.fork (.fork (.tip 168) (.tip 765)) (.tip 480))) (.fork (.fork (.fork (.tip
    89) (.tip 685)) (.fork (.tip 399) (.tip 984))) (.fork (.fork (.tip 252) (.tip 831)) (.tip
    552)))) (.fork (.fork (.fork (.fork (.tip 55) (.tip 653)) (.fork (.tip 356) (.tip 944))) (.fork
    (.fork (.tip 212) (.tip 799)) (.tip 520))) (.fork (.fork (.fork (.tip 128) (.tip 719)) (.fork
    (.tip 437) (.tip 1022))) (.fork (.fork (.tip 291) (.tip 866)) (.tip 584)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 8) (.tip 608)) (.fork (.tip 315) (.tip 900))) (.fork (.fork
    (.tip 159) (.tip 753)) (.fork (.tip 469) (.tip 1046)))) (.fork (.fork (.fork (.tip 81) (.tip
    677)) (.fork (.tip 387) (.tip 976))) (.fork (.fork (.tip 241) (.tip 823)) (.tip 544)))) (.fork
    (.fork (.fork (.fork (.tip 47) (.tip 645)) (.fork (.tip 348) (.tip 932))) (.fork (.fork (.tip
    202) (.tip 791)) (.tip 512))) (.fork (.fork (.fork (.tip 118) (.tip 709)) (.fork (.tip 426)
    (.tip 1014))) (.fork (.fork (.tip 283) (.tip 856)) (.tip 576))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 27) (.tip 627)) (.fork (.tip 331) (.tip 916))) (.fork (.fork (.tip 179) (.tip 774))
    (.tip 491))) (.fork (.fork (.fork (.tip 97) (.tip 693)) (.fork (.tip 407) (.tip 995))) (.fork
    (.fork (.tip 263) (.tip 839)) (.tip 560)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 661))
    (.fork (.tip 366) (.tip 956))) (.fork (.fork (.tip 223) (.tip 807)) (.tip 528))) (.fork (.fork
    (.fork (.tip 138) (.tip 731)) (.fork (.tip 449) (.tip 1030))) (.fork (.fork (.tip 299) (.tip
    877)) (.tip 592))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 604))
    (.fork (.tip 311) (.tip 894))) (.fork (.fork (.tip 154) (.tip 747)) (.fork (.tip 464) (.tip
    1042)))) (.fork (.fork (.fork (.tip 77) (.tip 673)) (.fork (.tip 381) (.tip 972))) (.fork (.fork
    (.tip 237) (.tip 819)) (.tip 540)))) (.fork (.fork (.fork (.fork (.tip 42) (.tip 641)) (.fork
    (.tip 344) (.tip 928))) (.fork (.fork (.tip 196) (.tip 787)) (.tip 507))) (.fork (.fork (.fork
    (.tip 113) (.tip 705)) (.fork (.tip 420) (.tip 1010))) (.fork (.fork (.tip 279) (.tip 851))
    (.tip 572))))) (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 623)) (.fork (.tip 327) (.tip
    912))) (.fork (.fork (.tip 174) (.tip 770)) (.tip 485))) (.fork (.fork (.fork (.tip 93) (.tip
    689)) (.fork (.tip 403) (.tip 990))) (.fork (.fork (.tip 258) (.tip 835)) (.tip 556)))) (.fork
    (.fork (.fork (.fork (.tip 59) (.tip 657)) (.fork (.tip 360) (.tip 950))) (.fork (.fork (.tip
    218) (.tip 803)) (.tip 524))) (.fork (.fork (.fork (.tip 133) (.tip 725)) (.fork (.tip 443)
    (.tip 1026))) (.fork (.fork (.tip 295) (.tip 872)) (.tip 588)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 12) (.tip 612)) (.fork (.tip 319) (.tip 904))) (.fork (.fork (.tip 163)
    (.tip 759)) (.fork (.tip 475) (.tip 1050)))) (.fork (.fork (.fork (.tip 85) (.tip 681)) (.fork
    (.tip 393) (.tip 980))) (.fork (.fork (.tip 247) (.tip 827)) (.tip 548)))) (.fork (.fork (.fork
    (.fork (.tip 51) (.tip 649)) (.fork (.tip 352) (.tip 938))) (.fork (.fork (.tip 206) (.tip 795))
    (.tip 516))) (.fork (.fork (.fork (.tip 123) (.tip 713)) (.fork (.tip 431) (.tip 1018))) (.fork
    (.fork (.tip 287) (.tip 861)) (.tip 580))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip
    631)) (.fork (.tip 335) (.tip 920))) (.fork (.fork (.tip 185) (.tip 778)) (.tip 496))) (.fork
    (.fork (.fork (.tip 102) (.tip 697)) (.fork (.tip 411) (.tip 1000))) (.fork (.fork (.tip 269)
    (.tip 843)) (.tip 564)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 665)) (.fork (.tip 371)
    (.tip 962))) (.fork (.fork (.tip 229) (.tip 811)) (.tip 532))) (.fork (.fork (.fork (.tip 144)
    (.tip 736)) (.fork (.tip 454) (.tip 1034))) (.fork (.fork (.tip 303) (.tip 883)) (.tip
    596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 602)) (.fork
    (.tip 309) (.tip 891))) (.fork (.fork (.tip 152) (.tip 744)) (.fork (.tip 461) (.tip 1040))))
    (.fork (.fork (.fork (.tip 75) (.tip 671)) (.fork (.tip 379) (.tip 969))) (.fork (.fork (.tip
    235) (.tip 817)) (.tip 538)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 638)) (.fork (.tip
    341) (.tip 926))) (.fork (.fork (.tip 193) (.tip 785)) (.tip 505))) (.fork (.fork (.fork (.tip
    110) (.tip 703)) (.fork (.tip 417) (.tip 1008))) (.fork (.fork (.tip 277) (.tip 849)) (.tip
    570))))) (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 621)) (.fork (.tip 325) (.tip 910)))
    (.fork (.fork (.tip 171) (.tip 768)) (.tip 482))) (.fork (.fork (.fork (.tip 91) (.tip 687))
    (.fork (.tip 401) (.tip 987))) (.fork (.fork (.tip 255) (.tip 833)) (.tip 554)))) (.fork (.fork
    (.fork (.fork (.tip 57) (.tip 655)) (.fork (.tip 358) (.tip 947))) (.fork (.fork (.tip 215)
    (.tip 801)) (.tip 522))) (.fork (.fork (.fork (.tip 131) (.tip 722)) (.fork (.tip 440) (.tip
    1024))) (.fork (.fork (.tip 293) (.tip 869)) (.tip 586)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 10) (.tip 610)) (.fork (.tip 317) (.tip 902))) (.fork (.fork (.tip 161) (.tip 756))
    (.fork (.tip 472) (.tip 1048)))) (.fork (.fork (.fork (.tip 83) (.tip 679)) (.fork (.tip 390)
    (.tip 978))) (.fork (.fork (.tip 244) (.tip 825)) (.tip 546)))) (.fork (.fork (.fork (.fork
    (.tip 49) (.tip 647)) (.fork (.tip 350) (.tip 935))) (.fork (.fork (.tip 204) (.tip 793)) (.tip
    514))) (.fork (.fork (.fork (.tip 120) (.tip 711)) (.fork (.tip 428) (.tip 1016))) (.fork (.fork
    (.tip 285) (.tip 859)) (.tip 578))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 629))
    (.fork (.tip 333) (.tip 918))) (.fork (.fork (.tip 182) (.tip 776)) (.tip 494))) (.fork (.fork
    (.fork (.tip 99) (.tip 695)) (.fork (.tip 409) (.tip 998))) (.fork (.fork (.tip 266) (.tip 841))
    (.tip 562)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 663)) (.fork (.tip 368) (.tip 959)))
    (.fork (.fork (.tip 226) (.tip 809)) (.tip 530))) (.fork (.fork (.fork (.tip 141) (.tip 733))
    (.fork (.tip 451) (.tip 1032))) (.fork (.fork (.tip 301) (.tip 880)) (.tip 594))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 606)) (.fork (.tip 313) (.tip 897)))
    (.fork (.fork (.tip 157) (.tip 750)) (.fork (.tip 467) (.tip 1044)))) (.fork (.fork (.fork (.tip
    79) (.tip 675)) (.fork (.tip 384) (.tip 974))) (.fork (.fork (.tip 239) (.tip 821)) (.tip
    542)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 643)) (.fork (.tip 346) (.tip 930))) (.fork
    (.fork (.tip 199) (.tip 789)) (.tip 510))) (.fork (.fork (.fork (.tip 116) (.tip 707)) (.fork
    (.tip 423) (.tip 1012))) (.fork (.fork (.tip 281) (.tip 853)) (.tip 574))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 25) (.tip 625)) (.fork (.tip 329) (.tip 914))) (.fork (.fork (.tip
    177) (.tip 772)) (.tip 488))) (.fork (.fork (.fork (.tip 95) (.tip 691)) (.fork (.tip 405) (.tip
    992))) (.fork (.fork (.tip 260) (.tip 837)) (.tip 558)))) (.fork (.fork (.fork (.fork (.tip 61)
    (.tip 659)) (.fork (.tip 363) (.tip 953))) (.fork (.fork (.tip 221) (.tip 805)) (.tip 526)))
    (.fork (.fork (.fork (.tip 136) (.tip 728)) (.fork (.tip 446) (.tip 1028))) (.fork (.fork (.tip
    297) (.tip 874)) (.tip 590)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 615))
    (.fork (.tip 321) (.tip 906))) (.fork (.fork (.tip 166) (.tip 762)) (.fork (.tip 478) (.tip
    1053)))) (.fork (.fork (.fork (.tip 87) (.tip 683)) (.fork (.tip 396) (.tip 982))) (.fork (.fork
    (.tip 250) (.tip 829)) (.tip 550)))) (.fork (.fork (.fork (.fork (.tip 53) (.tip 651)) (.fork
    (.tip 354) (.tip 941))) (.fork (.fork (.tip 209) (.tip 797)) (.tip 518))) (.fork (.fork (.fork
    (.tip 125) (.tip 716)) (.fork (.tip 434) (.tip 1020))) (.fork (.fork (.tip 289) (.tip 864))
    (.tip 582))))) (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 633)) (.fork (.tip 337) (.tip
    922))) (.fork (.fork (.tip 188) (.tip 780)) (.tip 499))) (.fork (.fork (.fork (.tip 105) (.tip
    699)) (.fork (.tip 413) (.tip 1003))) (.fork (.fork (.tip 272) (.tip 845)) (.tip 566)))) (.fork
    (.fork (.fork (.fork (.tip 71) (.tip 667)) (.fork (.tip 374) (.tip 964))) (.fork (.fork (.tip
    231) (.tip 813)) (.tip 534))) (.fork (.fork (.fork (.tip 147) (.tip 738)) (.fork (.tip 456)
    (.tip 1036))) (.fork (.fork (.tip 305) (.tip 885)) (.tip 598))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 601)) (.fork (.tip 308) (.tip 889)))
    (.fork (.fork (.tip 150) (.tip 742)) (.fork (.tip 459) (.tip 1039)))) (.fork (.fork (.fork (.tip
    74) (.tip 670)) (.fork (.tip 377) (.tip 967))) (.fork (.fork (.tip 234) (.tip 816)) (.tip
    537)))) (.fork (.fork (.fork (.fork (.tip 38) (.tip 636)) (.fork (.tip 340) (.tip 925))) (.fork
    (.fork (.tip 191) (.tip 783)) (.tip 503))) (.fork (.fork (.fork (.tip 109) (.tip 702)) (.fork
    (.tip 416) (.tip 1007))) (.fork (.fork (.tip 276) (.tip 848)) (.tip 569))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 17) (.tip 619)) (.fork (.tip 324) (.tip 909))) (.fork (.fork (.tip
    169) (.tip 766)) (.tip 481))) (.fork (.fork (.fork (.tip 90) (.tip 686)) (.fork (.tip 400) (.tip
    985))) (.fork (.fork (.tip 253) (.tip 832)) (.tip 553)))) (.fork (.fork (.fork (.fork (.tip 56)
    (.tip 654)) (.fork (.tip 357) (.tip 945))) (.fork (.fork (.tip 213) (.tip 800)) (.tip 521)))
    (.fork (.fork (.fork (.tip 129) (.tip 720)) (.fork (.tip 438) (.tip 1023))) (.fork (.fork (.tip
    292) (.tip 867)) (.tip 585)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 609))
    (.fork (.tip 316) (.tip 901))) (.fork (.fork (.tip 160) (.tip 754)) (.fork (.tip 470) (.tip
    1047)))) (.fork (.fork (.fork (.tip 82) (.tip 678)) (.fork (.tip 388) (.tip 977))) (.fork (.fork
    (.tip 242) (.tip 824)) (.tip 545)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 646)) (.fork
    (.tip 349) (.tip 933))) (.fork (.fork (.tip 203) (.tip 792)) (.tip 513))) (.fork (.fork (.fork
    (.tip 119) (.tip 710)) (.fork (.tip 427) (.tip 1015))) (.fork (.fork (.tip 284) (.tip 857))
    (.tip 577))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 628)) (.fork (.tip 332) (.tip
    917))) (.fork (.fork (.tip 180) (.tip 775)) (.tip 492))) (.fork (.fork (.fork (.tip 98) (.tip
    694)) (.fork (.tip 408) (.tip 996))) (.fork (.fork (.tip 264) (.tip 840)) (.tip 561)))) (.fork
    (.fork (.fork (.fork (.tip 64) (.tip 662)) (.fork (.tip 367) (.tip 957))) (.fork (.fork (.tip
    224) (.tip 808)) (.tip 529))) (.fork (.fork (.fork (.tip 139) (.tip 732)) (.fork (.tip 450)
    (.tip 1031))) (.fork (.fork (.tip 300) (.tip 878)) (.tip 593))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 5) (.tip 605)) (.fork (.tip 312) (.tip 895))) (.fork (.fork (.tip
    155) (.tip 748)) (.fork (.tip 465) (.tip 1043)))) (.fork (.fork (.fork (.tip 78) (.tip 674))
    (.fork (.tip 382) (.tip 973))) (.fork (.fork (.tip 238) (.tip 820)) (.tip 541)))) (.fork (.fork
    (.fork (.fork (.tip 43) (.tip 642)) (.fork (.tip 345) (.tip 929))) (.fork (.fork (.tip 197)
    (.tip 788)) (.tip 508))) (.fork (.fork (.fork (.tip 114) (.tip 706)) (.fork (.tip 421) (.tip
    1011))) (.fork (.fork (.tip 280) (.tip 852)) (.tip 573))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 23) (.tip 624)) (.fork (.tip 328) (.tip 913))) (.fork (.fork (.tip 175) (.tip 771)) (.tip
    486))) (.fork (.fork (.fork (.tip 94) (.tip 690)) (.fork (.tip 404) (.tip 991))) (.fork (.fork
    (.tip 259) (.tip 836)) (.tip 557)))) (.fork (.fork (.fork (.fork (.tip 60) (.tip 658)) (.fork
    (.tip 361) (.tip 951))) (.fork (.fork (.tip 219) (.tip 804)) (.tip 525))) (.fork (.fork (.fork
    (.tip 134) (.tip 726)) (.fork (.tip 444) (.tip 1027))) (.fork (.fork (.tip 296) (.tip 873))
    (.tip 589)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 613)) (.fork (.tip
    320) (.tip 905))) (.fork (.fork (.tip 164) (.tip 760)) (.fork (.tip 476) (.tip 1051)))) (.fork
    (.fork (.fork (.tip 86) (.tip 682)) (.fork (.tip 394) (.tip 981))) (.fork (.fork (.tip 248)
    (.tip 828)) (.tip 549)))) (.fork (.fork (.fork (.fork (.tip 52) (.tip 650)) (.fork (.tip 353)
    (.tip 939))) (.fork (.fork (.tip 207) (.tip 796)) (.tip 517))) (.fork (.fork (.fork (.tip 124)
    (.tip 714)) (.fork (.tip 432) (.tip 1019))) (.fork (.fork (.tip 288) (.tip 862)) (.tip 581)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 632)) (.fork (.tip 336) (.tip 921))) (.fork
    (.fork (.tip 186) (.tip 779)) (.tip 497))) (.fork (.fork (.fork (.tip 103) (.tip 698)) (.fork
    (.tip 412) (.tip 1001))) (.fork (.fork (.tip 270) (.tip 844)) (.tip 565)))) (.fork (.fork (.fork
    (.fork (.tip 70) (.tip 666)) (.fork (.tip 372) (.tip 963))) (.fork (.fork (.tip 230) (.tip 812))
    (.tip 533))) (.fork (.fork (.fork (.tip 145) (.tip 737)) (.fork (.tip 455) (.tip 1035))) (.fork
    (.fork (.tip 304) (.tip 884)) (.tip 597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 3) (.tip 603)) (.fork (.tip 310) (.tip 892))) (.fork (.fork (.tip 153) (.tip 745))
    (.fork (.tip 462) (.tip 1041)))) (.fork (.fork (.fork (.tip 76) (.tip 672)) (.fork (.tip 380)
    (.tip 970))) (.fork (.fork (.tip 236) (.tip 818)) (.tip 539)))) (.fork (.fork (.fork (.fork
    (.tip 40) (.tip 639)) (.fork (.tip 342) (.tip 927))) (.fork (.fork (.tip 194) (.tip 786)) (.tip
    506))) (.fork (.fork (.fork (.tip 111) (.tip 704)) (.fork (.tip 418) (.tip 1009))) (.fork (.fork
    (.tip 278) (.tip 850)) (.tip 571))))) (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 622))
    (.fork (.tip 326) (.tip 911))) (.fork (.fork (.tip 172) (.tip 769)) (.tip 483))) (.fork (.fork
    (.fork (.tip 92) (.tip 688)) (.fork (.tip 402) (.tip 988))) (.fork (.fork (.tip 256) (.tip 834))
    (.tip 555)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip 656)) (.fork (.tip 359) (.tip 948)))
    (.fork (.fork (.tip 216) (.tip 802)) (.tip 523))) (.fork (.fork (.fork (.tip 132) (.tip 723))
    (.fork (.tip 441) (.tip 1025))) (.fork (.fork (.tip 294) (.tip 870)) (.tip 587)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 611)) (.fork (.tip 318) (.tip 903))) (.fork
    (.fork (.tip 162) (.tip 757)) (.fork (.tip 473) (.tip 1049)))) (.fork (.fork (.fork (.tip 84)
    (.tip 680)) (.fork (.tip 391) (.tip 979))) (.fork (.fork (.tip 245) (.tip 826)) (.tip 547))))
    (.fork (.fork (.fork (.fork (.tip 50) (.tip 648)) (.fork (.tip 351) (.tip 936))) (.fork (.fork
    (.tip 205) (.tip 794)) (.tip 515))) (.fork (.fork (.fork (.tip 121) (.tip 712)) (.fork (.tip
    429) (.tip 1017))) (.fork (.fork (.tip 286) (.tip 860)) (.tip 579))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 30) (.tip 630)) (.fork (.tip 334) (.tip 919))) (.fork (.fork (.tip 183)
    (.tip 777)) (.tip 495))) (.fork (.fork (.fork (.tip 100) (.tip 696)) (.fork (.tip 410) (.tip
    999))) (.fork (.fork (.tip 267) (.tip 842)) (.tip 563)))) (.fork (.fork (.fork (.fork (.tip 67)
    (.tip 664)) (.fork (.tip 369) (.tip 960))) (.fork (.fork (.tip 227) (.tip 810)) (.tip 531)))
    (.fork (.fork (.fork (.tip 142) (.tip 734)) (.fork (.tip 452) (.tip 1033))) (.fork (.fork (.tip
    302) (.tip 881)) (.tip 595))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7)
    (.tip 607)) (.fork (.tip 314) (.tip 898))) (.fork (.fork (.tip 158) (.tip 751)) (.fork (.tip
    468) (.tip 1045)))) (.fork (.fork (.fork (.tip 80) (.tip 676)) (.fork (.tip 385) (.tip 975)))
    (.fork (.fork (.tip 240) (.tip 822)) (.tip 543)))) (.fork (.fork (.fork (.fork (.tip 46) (.tip
    644)) (.fork (.tip 347) (.tip 931))) (.fork (.fork (.tip 200) (.tip 790)) (.tip 511))) (.fork
    (.fork (.fork (.tip 117) (.tip 708)) (.fork (.tip 424) (.tip 1013))) (.fork (.fork (.tip 282)
    (.tip 854)) (.tip 575))))) (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 626)) (.fork (.tip
    330) (.tip 915))) (.fork (.fork (.tip 178) (.tip 773)) (.tip 489))) (.fork (.fork (.fork (.tip
    96) (.tip 692)) (.fork (.tip 406) (.tip 993))) (.fork (.fork (.tip 261) (.tip 838)) (.tip
    559)))) (.fork (.fork (.fork (.fork (.tip 62) (.tip 660)) (.fork (.tip 364) (.tip 954))) (.fork
    (.fork (.tip 222) (.tip 806)) (.tip 527))) (.fork (.fork (.fork (.tip 137) (.tip 729)) (.fork
    (.tip 447) (.tip 1029))) (.fork (.fork (.tip 298) (.tip 875)) (.tip 591)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 15) (.tip 616)) (.fork (.tip 322) (.tip 907))) (.fork (.fork
    (.tip 167) (.tip 763)) (.fork (.tip 479) (.tip 1054)))) (.fork (.fork (.fork (.tip 88) (.tip
    684)) (.fork (.tip 397) (.tip 983))) (.fork (.fork (.tip 251) (.tip 830)) (.tip 551)))) (.fork
    (.fork (.fork (.fork (.tip 54) (.tip 652)) (.fork (.tip 355) (.tip 942))) (.fork (.fork (.tip
    210) (.tip 798)) (.tip 519))) (.fork (.fork (.fork (.tip 126) (.tip 717)) (.fork (.tip 435)
    (.tip 1021))) (.fork (.fork (.tip 290) (.tip 865)) (.tip 583))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 35) (.tip 634)) (.fork (.tip 338) (.tip 923))) (.fork (.fork (.tip 189) (.tip 781))
    (.tip 500))) (.fork (.fork (.fork (.tip 106) (.tip 700)) (.fork (.tip 414) (.tip 1004))) (.fork
    (.fork (.tip 273) (.tip 846)) (.tip 567)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 668))
    (.fork (.tip 375) (.tip 965))) (.fork (.fork (.tip 232) (.tip 814)) (.tip 535))) (.fork (.fork
    (.fork (.tip 148) (.tip 739)) (.fork (.tip 457) (.tip 1037))) (.fork (.fork (.tip 306) (.tip
    886)) (.tip 599)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 14112)) (.tip 6784)) (.fork (.tip 3376) (.tip 10528))) (.fork
    (.fork (.tip 1792) (.tip 8753)) (.fork (.tip 5216) (.tip 12369)))) (.fork (.fork (.fork (.tip
    912) (.tip 7808)) (.fork (.tip 4304) (.tip 11536))) (.fork (.fork (.tip 2577) (.tip 9776))
    (.fork (.tip 6001) (.tip 13232))))) (.fork (.fork (.fork (.fork (.tip 464) (.tip 7296)) (.fork
    (.tip 3792) (.tip 11024))) (.fork (.fork (.tip 2192) (.tip 9264)) (.fork (.tip 5648) (.tip
    12864)))) (.fork (.fork (.fork (.tip 1392) (.tip 8320)) (.fork (.tip 4800) (.tip 12000))) (.fork
    (.fork (.tip 2960) (.tip 10176)) (.fork (.tip 6400) (.tip 13664)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 256) (.tip 14368)) (.tip 7040)) (.fork (.tip 3552) (.tip 10769)))
    (.fork (.fork (.tip 1984) (.tip 9008)) (.fork (.tip 5392) (.tip 12608)))) (.fork (.fork (.fork
    (.tip 1136) (.tip 8064)) (.fork (.tip 4560) (.tip 11792))) (.fork (.fork (.tip 2769) (.tip
    10000)) (.fork (.tip 6208) (.tip 13440))))) (.fork (.fork (.fork (.fork (.tip 656) (.tip 7552))
    (.fork (.tip 4048) (.tip 11280))) (.fork (.fork (.tip 2385) (.tip 9520)) (.fork (.tip 5840)
    (.tip 13056)))) (.fork (.fork (.fork (.tip 1585) (.tip 8528)) (.fork (.tip 5024) (.tip 12192)))
    (.fork (.fork (.tip 3184) (.tip 10353)) (.fork (.tip 6592) (.tip 13856))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 14240)) (.tip 6912)) (.fork (.tip 3472)
    (.tip 10656))) (.fork (.fork (.tip 1888) (.tip 8880)) (.fork (.tip 5297) (.tip 12480)))) (.fork
    (.fork (.fork (.tip 1008) (.tip 7936)) (.fork (.tip 4432) (.tip 11664))) (.fork (.fork (.tip
    2672) (.tip 9904)) (.fork (.tip 6112) (.tip 13329))))) (.fork (.fork (.fork (.fork (.tip 560)
    (.tip 7424)) (.fork (.tip 3920) (.tip 11152))) (.fork (.fork (.tip 2304) (.tip 9392)) (.fork
    (.tip 5744) (.tip 12976)))) (.fork (.fork (.fork (.tip 1489) (.tip 8432)) (.fork (.tip 4928)
    (.tip 12096))) (.fork (.fork (.tip 3056) (.tip 10272)) (.fork (.tip 6496) (.tip 13760))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 337) (.tip 14496)) (.tip 7168)) (.fork (.tip
    3664) (.tip 10896))) (.fork (.fork (.tip 2080) (.tip 9136)) (.fork (.tip 5520) (.tip 12736))))
    (.fork (.fork (.fork (.tip 1264) (.tip 8192)) (.fork (.tip 4672) (.tip 11904))) (.fork (.fork
    (.tip 2864) (.tip 10080)) (.fork (.tip 6304) (.tip 13568))))) (.fork (.fork (.fork (.fork (.tip
    784) (.tip 7680)) (.fork (.tip 4176) (.tip 11408))) (.fork (.fork (.tip 2481) (.tip 9648))
    (.fork (.tip 5920) (.tip 13137)))) (.fork (.fork (.fork (.tip 1696) (.tip 8656)) (.fork (.tip
    5120) (.tip 12288))) (.fork (.fork (.tip 3280) (.tip 10448)) (.fork (.tip 6673) (.tip
    13984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 14176))
    (.tip 6848)) (.fork (.tip 3424) (.tip 10592))) (.fork (.fork (.tip 1840) (.tip 8816)) (.fork
    (.tip 5264) (.tip 12416)))) (.fork (.fork (.fork (.tip 945) (.tip 7872)) (.fork (.tip 4368)
    (.tip 11600))) (.fork (.fork (.tip 2624) (.tip 9840)) (.fork (.tip 6064) (.tip 13280))))) (.fork
    (.fork (.fork (.fork (.tip 497) (.tip 7360)) (.fork (.tip 3856) (.tip 11088))) (.fork (.fork
    (.tip 2256) (.tip 9328)) (.fork (.tip 5696) (.tip 12928)))) (.fork (.fork (.fork (.tip 1456)
    (.tip 8384)) (.fork (.tip 4864) (.tip 12049))) (.fork (.fork (.tip 2993) (.tip 10225)) (.fork
    (.tip 6449) (.tip 13712)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 14432))
    (.tip 7104)) (.fork (.tip 3600) (.tip 10832))) (.fork (.fork (.tip 2032) (.tip 9072)) (.fork
    (.tip 5456) (.tip 12672)))) (.fork (.fork (.fork (.tip 1200) (.tip 8128)) (.fork (.tip 4624)
    (.tip 11856))) (.fork (.fork (.tip 2816) (.tip 10033)) (.fork (.tip 6256) (.tip 13504)))))
    (.fork (.fork (.fork (.fork (.tip 720) (.tip 7616)) (.fork (.tip 4112) (.tip 11344))) (.fork
    (.fork (.tip 2448) (.tip 9584)) (.fork (.tip 5873) (.tip 13104)))) (.fork (.fork (.fork (.tip
    1632) (.tip 8592)) (.fork (.tip 5072) (.tip 12240))) (.fork (.fork (.tip 3232) (.tip 10400))
    (.fork (.tip 6640) (.tip 13920))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    192) (.tip 14304)) (.tip 6976)) (.fork (.tip 3505) (.tip 10720))) (.fork (.fork (.tip 1937)
    (.tip 8944)) (.fork (.tip 5344) (.tip 12544)))) (.fork (.fork (.fork (.tip 1072) (.tip 8000))
    (.fork (.tip 4496) (.tip 11728))) (.fork (.fork (.tip 2720) (.tip 9952)) (.fork (.tip 6161)
    (.tip 13376))))) (.fork (.fork (.fork (.fork (.tip 593) (.tip 7488)) (.fork (.tip 3984) (.tip
    11216))) (.fork (.fork (.tip 2352) (.tip 9456)) (.fork (.tip 5792) (.tip 13009)))) (.fork (.fork
    (.fork (.tip 1536) (.tip 8465)) (.fork (.tip 4976) (.tip 12145))) (.fork (.fork (.tip 3120)
    (.tip 10320)) (.fork (.tip 6544) (.tip 13808)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 400) (.tip 14545)) (.tip 7232)) (.fork (.tip 3728) (.tip 10960))) (.fork (.fork (.tip
    2129) (.tip 9200)) (.fork (.tip 5584) (.tip 12800)))) (.fork (.fork (.fork (.tip 1328) (.tip
    8256)) (.fork (.tip 4736) (.tip 11952))) (.fork (.fork (.tip 2897) (.tip 10128)) (.fork (.tip
    6352) (.tip 13616))))) (.fork (.fork (.fork (.fork (.tip 848) (.tip 7744)) (.fork (.tip 4240)
    (.tip 11472))) (.fork (.fork (.tip 2528) (.tip 9712)) (.fork (.tip 5968) (.tip 13184)))) (.fork
    (.fork (.fork (.tip 1744) (.tip 8720)) (.fork (.tip 5168) (.tip 12336))) (.fork (.fork (.tip
    3328) (.tip 10481)) (.fork (.tip 6736) (.tip 14048))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 32) (.tip 14144)) (.tip 6816)) (.fork (.tip 3392) (.tip
    10560))) (.fork (.fork (.tip 1809) (.tip 8784)) (.fork (.tip 5233) (.tip 12400)))) (.fork (.fork
    (.fork (.tip 928) (.tip 7840)) (.fork (.tip 4336) (.tip 11568))) (.fork (.fork (.tip 2608) (.tip
    9808)) (.fork (.tip 6032) (.tip 13248))))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 7328))
    (.fork (.tip 3824) (.tip 11056))) (.fork (.fork (.tip 2224) (.tip 9296)) (.fork (.tip 5680)
    (.tip 12896)))) (.fork (.fork (.fork (.tip 1424) (.tip 8352)) (.fork (.tip 4832) (.tip 12032)))
    (.fork (.fork (.tip 2976) (.tip 10208)) (.fork (.tip 6432) (.tip 13681)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 273) (.tip 14400)) (.tip 7072)) (.fork (.tip 3569) (.tip
    10800))) (.fork (.fork (.tip 2001) (.tip 9040)) (.fork (.tip 5424) (.tip 12640)))) (.fork (.fork
    (.fork (.tip 1168) (.tip 8096)) (.fork (.tip 4592) (.tip 11824))) (.fork (.fork (.tip 2800)
    (.tip 10016)) (.fork (.tip 6225) (.tip 13472))))) (.fork (.fork (.fork (.fork (.tip 688) (.tip
    7584)) (.fork (.tip 4080) (.tip 11312))) (.fork (.fork (.tip 2416) (.tip 9552)) (.fork (.tip
    5856) (.tip 13073)))) (.fork (.fork (.fork (.tip 1616) (.tip 8560)) (.fork (.tip 5041) (.tip
    12209))) (.fork (.fork (.tip 3216) (.tip 10384)) (.fork (.tip 6609) (.tip 13888))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 14272)) (.tip 6944)) (.fork (.tip
    3488) (.tip 10688))) (.fork (.fork (.tip 1920) (.tip 8912)) (.fork (.tip 5328) (.tip 12512))))
    (.fork (.fork (.fork (.tip 1040) (.tip 7968)) (.fork (.tip 4464) (.tip 11696))) (.fork (.fork
    (.tip 2688) (.tip 9936)) (.fork (.tip 6144) (.tip 13360))))) (.fork (.fork (.fork (.fork (.tip
    576) (.tip 7456)) (.fork (.tip 3952) (.tip 11184))) (.fork (.fork (.tip 2321) (.tip 9424))
    (.fork (.tip 5760) (.tip 12992)))) (.fork (.fork (.fork (.tip 1520) (.tip 8448)) (.fork (.tip
    4945) (.tip 12128))) (.fork (.fork (.tip 3088) (.tip 10289)) (.fork (.tip 6513) (.tip
    13777)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 14528)) (.tip 7200))
    (.fork (.tip 3696) (.tip 10928))) (.fork (.fork (.tip 2112) (.tip 9168)) (.fork (.tip 5552)
    (.tip 12768)))) (.fork (.fork (.fork (.tip 1296) (.tip 8224)) (.fork (.tip 4704) (.tip 11921)))
    (.fork (.fork (.tip 2880) (.tip 10097)) (.fork (.tip 6321) (.tip 13585))))) (.fork (.fork (.fork
    (.fork (.tip 816) (.tip 7712)) (.fork (.tip 4208) (.tip 11440))) (.fork (.fork (.tip 2512) (.tip
    9680)) (.fork (.tip 5937) (.tip 13168)))) (.fork (.fork (.fork (.tip 1713) (.tip 8688)) (.fork
    (.tip 5137) (.tip 12305))) (.fork (.fork (.tip 3296) (.tip 10464)) (.fork (.tip 6704) (.tip
    14016)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 14208))
    (.tip 6880)) (.fork (.tip 3441) (.tip 10624))) (.fork (.fork (.tip 1872) (.tip 8848)) (.fork
    (.tip 5280) (.tip 12448)))) (.fork (.fork (.fork (.tip 976) (.tip 7904)) (.fork (.tip 4400)
    (.tip 11632))) (.fork (.fork (.tip 2641) (.tip 9872)) (.fork (.tip 6080) (.tip 13312))))) (.fork
    (.fork (.fork (.fork (.tip 528) (.tip 7392)) (.fork (.tip 3888) (.tip 11120))) (.fork (.fork
    (.tip 2272) (.tip 9360)) (.fork (.tip 5713) (.tip 12945)))) (.fork (.fork (.fork (.tip 1472)
    (.tip 8401)) (.fork (.tip 4896) (.tip 12080))) (.fork (.fork (.tip 3024) (.tip 10256)) (.fork
    (.tip 6480) (.tip 13728)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 14464))
    (.tip 7136)) (.fork (.tip 3632) (.tip 10864))) (.fork (.fork (.tip 2064) (.tip 9104)) (.fork
    (.tip 5488) (.tip 12704)))) (.fork (.fork (.fork (.tip 1232) (.tip 8160)) (.fork (.tip 4656)
    (.tip 11888))) (.fork (.fork (.tip 2833) (.tip 10064)) (.fork (.tip 6288) (.tip 13536)))))
    (.fork (.fork (.fork (.fork (.tip 752) (.tip 7648)) (.fork (.tip 4144) (.tip 11376))) (.fork
    (.fork (.tip 2464) (.tip 9616)) (.fork (.tip 5904) (.tip 13120)))) (.fork (.fork (.fork (.tip
    1664) (.tip 8624)) (.fork (.tip 5088) (.tip 12272))) (.fork (.fork (.tip 3249) (.tip 10417))
    (.fork (.tip 6656) (.tip 13952))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    224) (.tip 14336)) (.tip 7008)) (.fork (.tip 3536) (.tip 10752))) (.fork (.fork (.tip 1968)
    (.tip 8976)) (.fork (.tip 5361) (.tip 12576)))) (.fork (.fork (.fork (.tip 1104) (.tip 8032))
    (.fork (.tip 4528) (.tip 11760))) (.fork (.fork (.tip 2752) (.tip 9969)) (.fork (.tip 6192)
    (.tip 13408))))) (.fork (.fork (.fork (.fork (.tip 624) (.tip 7520)) (.fork (.tip 4016) (.tip
    11248))) (.fork (.fork (.tip 2368) (.tip 9488)) (.fork (.tip 5809) (.tip 13040)))) (.fork (.fork
    (.fork (.tip 1568) (.tip 8496)) (.fork (.tip 4992) (.tip 12176))) (.fork (.fork (.tip 3152)
    (.tip 10336)) (.fork (.tip 6560) (.tip 13824)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 432) (.tip 14576)) (.tip 7264)) (.fork (.tip 3760) (.tip 10992))) (.fork (.fork (.tip
    2160) (.tip 9232)) (.fork (.tip 5616) (.tip 12832)))) (.fork (.fork (.fork (.tip 1360) (.tip
    8288)) (.fork (.tip 4768) (.tip 11984))) (.fork (.fork (.tip 2928) (.tip 10160)) (.fork (.tip
    6368) (.tip 13632))))) (.fork (.fork (.fork (.fork (.tip 880) (.tip 7776)) (.fork (.tip 4272)
    (.tip 11504))) (.fork (.fork (.tip 2560) (.tip 9744)) (.fork (.tip 5984) (.tip 13201)))) (.fork
    (.fork (.fork (.tip 1776) (.tip 8736)) (.fork (.tip 5200) (.tip 12352))) (.fork (.fork (.tip
    3345) (.tip 10512)) (.fork (.tip 6752) (.tip 14080)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 14128)) (.tip 6800)) (.fork (.tip 3377) (.tip
    10544))) (.fork (.fork (.tip 1808) (.tip 8768)) (.fork (.tip 5232) (.tip 12384)))) (.fork (.fork
    (.fork (.tip 913) (.tip 7824)) (.fork (.tip 4320) (.tip 11552))) (.fork (.fork (.tip 2592) (.tip
    9792)) (.fork (.tip 6016) (.tip 13233))))) (.fork (.fork (.fork (.fork (.tip 465) (.tip 7312))
    (.fork (.tip 3808) (.tip 11040))) (.fork (.fork (.tip 2208) (.tip 9280)) (.fork (.tip 5664)
    (.tip 12880)))) (.fork (.fork (.fork (.tip 1408) (.tip 8336)) (.fork (.tip 4816) (.tip 12016)))
    (.fork (.fork (.tip 2961) (.tip 10192)) (.fork (.tip 6416) (.tip 13680)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 272) (.tip 14384)) (.tip 7056)) (.fork (.tip 3568) (.tip
    10784))) (.fork (.fork (.tip 2000) (.tip 9024)) (.fork (.tip 5408) (.tip 12624)))) (.fork (.fork
    (.fork (.tip 1152) (.tip 8080)) (.fork (.tip 4576) (.tip 11808))) (.fork (.fork (.tip 2784)
    (.tip 10001)) (.fork (.tip 6224) (.tip 13456))))) (.fork (.fork (.fork (.fork (.tip 672) (.tip
    7568)) (.fork (.tip 4064) (.tip 11296))) (.fork (.fork (.tip 2400) (.tip 9536)) (.fork (.tip
    5841) (.tip 13072)))) (.fork (.fork (.fork (.tip 1600) (.tip 8544)) (.fork (.tip 5040) (.tip
    12208))) (.fork (.fork (.tip 3200) (.tip 10368)) (.fork (.tip 6608) (.tip 13872))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 14256)) (.tip 6928)) (.fork (.tip
    3473) (.tip 10672))) (.fork (.fork (.tip 1904) (.tip 8896)) (.fork (.tip 5312) (.tip 12496))))
    (.fork (.fork (.fork (.tip 1024) (.tip 7952)) (.fork (.tip 4448) (.tip 11680))) (.fork (.fork
    (.tip 2673) (.tip 9920)) (.fork (.tip 6128) (.tip 13344))))) (.fork (.fork (.fork (.fork (.tip
    561) (.tip 7440)) (.fork (.tip 3936) (.tip 11168))) (.fork (.fork (.tip 2320) (.tip 9408))
    (.fork (.tip 5745) (.tip 12977)))) (.fork (.fork (.fork (.tip 1504) (.tip 8433)) (.fork (.tip
    4944) (.tip 12112))) (.fork (.fork (.tip 3072) (.tip 10288)) (.fork (.tip 6512) (.tip
    13776)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 352) (.tip 14512)) (.tip 7184))
    (.fork (.tip 3680) (.tip 10912))) (.fork (.fork (.tip 2096) (.tip 9152)) (.fork (.tip 5536)
    (.tip 12752)))) (.fork (.fork (.fork (.tip 1280) (.tip 8208)) (.fork (.tip 4688) (.tip 11920)))
    (.fork (.fork (.tip 2865) (.tip 10096)) (.fork (.tip 6320) (.tip 13584))))) (.fork (.fork (.fork
    (.fork (.tip 800) (.tip 7696)) (.fork (.tip 4192) (.tip 11424))) (.fork (.fork (.tip 2496) (.tip
    9664)) (.fork (.tip 5936) (.tip 13152)))) (.fork (.fork (.fork (.tip 1712) (.tip 8672)) (.fork
    (.tip 5136) (.tip 12304))) (.fork (.fork (.tip 3281) (.tip 10449)) (.fork (.tip 6688) (.tip
    14000)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 14192))
    (.tip 6864)) (.fork (.tip 3440) (.tip 10608))) (.fork (.fork (.tip 1856) (.tip 8832)) (.fork
    (.tip 5265) (.tip 12432)))) (.fork (.fork (.fork (.tip 960) (.tip 7888)) (.fork (.tip 4384)
    (.tip 11616))) (.fork (.fork (.tip 2640) (.tip 9856)) (.fork (.tip 6065) (.tip 13296))))) (.fork
    (.fork (.fork (.fork (.tip 512) (.tip 7376)) (.fork (.tip 3872) (.tip 11104))) (.fork (.fork
    (.tip 2257) (.tip 9344)) (.fork (.tip 5712) (.tip 12944)))) (.fork (.fork (.fork (.tip 1457)
    (.tip 8400)) (.fork (.tip 4880) (.tip 12064))) (.fork (.fork (.tip 3008) (.tip 10240)) (.fork
    (.tip 6464) (.tip 13713)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 305) (.tip 14448))
    (.tip 7120)) (.fork (.tip 3616) (.tip 10848))) (.fork (.fork (.tip 2048) (.tip 9088)) (.fork
    (.tip 5472) (.tip 12688)))) (.fork (.fork (.fork (.tip 1216) (.tip 8144)) (.fork (.tip 4640)
    (.tip 11872))) (.fork (.fork (.tip 2832) (.tip 10048)) (.fork (.tip 6272) (.tip 13520)))))
    (.fork (.fork (.fork (.fork (.tip 736) (.tip 7632)) (.fork (.tip 4128) (.tip 11360))) (.fork
    (.fork (.tip 2449) (.tip 9600)) (.fork (.tip 5888) (.tip 13105)))) (.fork (.fork (.fork (.tip
    1648) (.tip 8608)) (.fork (.tip 5073) (.tip 12256))) (.fork (.fork (.tip 3248) (.tip 10416))
    (.fork (.tip 6641) (.tip 13936))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    208) (.tip 14320)) (.tip 6992)) (.fork (.tip 3520) (.tip 10736))) (.fork (.fork (.tip 1952)
    (.tip 8960)) (.fork (.tip 5360) (.tip 12560)))) (.fork (.fork (.fork (.tip 1088) (.tip 8016))
    (.fork (.tip 4512) (.tip 11744))) (.fork (.fork (.tip 2736) (.tip 9968)) (.fork (.tip 6176)
    (.tip 13392))))) (.fork (.fork (.fork (.fork (.tip 608) (.tip 7504)) (.fork (.tip 4000) (.tip
    11232))) (.fork (.fork (.tip 2353) (.tip 9472)) (.fork (.tip 5808) (.tip 13024)))) (.fork (.fork
    (.fork (.tip 1552) (.tip 8480)) (.fork (.tip 4977) (.tip 12160))) (.fork (.fork (.tip 3136)
    (.tip 10321)) (.fork (.tip 6545) (.tip 13809)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 416) (.tip 14560)) (.tip 7248)) (.fork (.tip 3744) (.tip 10976))) (.fork (.fork (.tip
    2144) (.tip 9216)) (.fork (.tip 5600) (.tip 12816)))) (.fork (.fork (.fork (.tip 1344) (.tip
    8272)) (.fork (.tip 4752) (.tip 11968))) (.fork (.fork (.tip 2912) (.tip 10144)) (.fork (.tip
    6353) (.tip 13617))))) (.fork (.fork (.fork (.fork (.tip 864) (.tip 7760)) (.fork (.tip 4256)
    (.tip 11488))) (.fork (.fork (.tip 2544) (.tip 9728)) (.fork (.tip 5969) (.tip 13200)))) (.fork
    (.fork (.fork (.tip 1760) (.tip 8721)) (.fork (.tip 5184) (.tip 12337))) (.fork (.fork (.tip
    3344) (.tip 10496)) (.fork (.tip 6737) (.tip 14064))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 48) (.tip 14160)) (.tip 6832)) (.fork (.tip 3408) (.tip
    10576))) (.fork (.fork (.tip 1824) (.tip 8800)) (.fork (.tip 5248) (.tip 12401)))) (.fork (.fork
    (.fork (.tip 944) (.tip 7856)) (.fork (.tip 4352) (.tip 11584))) (.fork (.fork (.tip 2609) (.tip
    9824)) (.fork (.tip 6048) (.tip 13264))))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 7344))
    (.fork (.tip 3840) (.tip 11072))) (.fork (.fork (.tip 2240) (.tip 9312)) (.fork (.tip 5681)
    (.tip 12912)))) (.fork (.fork (.fork (.tip 1440) (.tip 8368)) (.fork (.tip 4848) (.tip 12048)))
    (.fork (.fork (.tip 2992) (.tip 10224)) (.fork (.tip 6448) (.tip 13696)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 288) (.tip 14416)) (.tip 7088)) (.fork (.tip 3584) (.tip
    10816))) (.fork (.fork (.tip 2016) (.tip 9056)) (.fork (.tip 5440) (.tip 12656)))) (.fork (.fork
    (.fork (.tip 1184) (.tip 8112)) (.fork (.tip 4608) (.tip 11840))) (.fork (.fork (.tip 2801)
    (.tip 10032)) (.fork (.tip 6240) (.tip 13488))))) (.fork (.fork (.fork (.fork (.tip 704) (.tip
    7600)) (.fork (.tip 4096) (.tip 11328))) (.fork (.fork (.tip 2432) (.tip 9568)) (.fork (.tip
    5872) (.tip 13088)))) (.fork (.fork (.fork (.tip 1617) (.tip 8576)) (.fork (.tip 5056) (.tip
    12224))) (.fork (.fork (.tip 3217) (.tip 10385)) (.fork (.tip 6624) (.tip 13904))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 14288)) (.tip 6960)) (.fork (.tip
    3504) (.tip 10704))) (.fork (.fork (.tip 1936) (.tip 8928)) (.fork (.tip 5329) (.tip 12528))))
    (.fork (.fork (.fork (.tip 1056) (.tip 7984)) (.fork (.tip 4480) (.tip 11712))) (.fork (.fork
    (.tip 2704) (.tip 9937)) (.fork (.tip 6160) (.tip 13361))))) (.fork (.fork (.fork (.fork (.tip
    592) (.tip 7472)) (.fork (.tip 3968) (.tip 11200))) (.fork (.fork (.tip 2336) (.tip 9440))
    (.fork (.tip 5776) (.tip 13008)))) (.fork (.fork (.fork (.tip 1521) (.tip 8464)) (.fork (.tip
    4960) (.tip 12144))) (.fork (.fork (.tip 3104) (.tip 10304)) (.fork (.tip 6528) (.tip
    13792)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 384) (.tip 14544)) (.tip 7216))
    (.fork (.tip 3712) (.tip 10944))) (.fork (.fork (.tip 2128) (.tip 9184)) (.fork (.tip 5568)
    (.tip 12784)))) (.fork (.fork (.fork (.tip 1312) (.tip 8240)) (.fork (.tip 4720) (.tip 11936)))
    (.fork (.fork (.tip 2896) (.tip 10112)) (.fork (.tip 6336) (.tip 13600))))) (.fork (.fork (.fork
    (.fork (.tip 832) (.tip 7728)) (.fork (.tip 4224) (.tip 11456))) (.fork (.fork (.tip 2513) (.tip
    9696)) (.fork (.tip 5952) (.tip 13169)))) (.fork (.fork (.fork (.tip 1728) (.tip 8704)) (.fork
    (.tip 5152) (.tip 12320))) (.fork (.fork (.tip 3312) (.tip 10480)) (.fork (.tip 6720) (.tip
    14032)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 14224))
    (.tip 6896)) (.fork (.tip 3456) (.tip 10640))) (.fork (.fork (.tip 1873) (.tip 8864)) (.fork
    (.tip 5296) (.tip 12464)))) (.fork (.fork (.fork (.tip 992) (.tip 7920)) (.fork (.tip 4416)
    (.tip 11648))) (.fork (.fork (.tip 2656) (.tip 9888)) (.fork (.tip 6096) (.tip 13328))))) (.fork
    (.fork (.fork (.fork (.tip 544) (.tip 7408)) (.fork (.tip 3904) (.tip 11136))) (.fork (.fork
    (.tip 2288) (.tip 9376)) (.fork (.tip 5728) (.tip 12960)))) (.fork (.fork (.fork (.tip 1488)
    (.tip 8416)) (.fork (.tip 4912) (.tip 12081))) (.fork (.fork (.tip 3040) (.tip 10257)) (.fork
    (.tip 6481) (.tip 13744)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 14480))
    (.tip 7152)) (.fork (.tip 3648) (.tip 10880))) (.fork (.fork (.tip 2065) (.tip 9120)) (.fork
    (.tip 5504) (.tip 12720)))) (.fork (.fork (.fork (.tip 1248) (.tip 8176)) (.fork (.tip 4657)
    (.tip 11889))) (.fork (.fork (.tip 2848) (.tip 10065)) (.fork (.tip 6289) (.tip 13552)))))
    (.fork (.fork (.fork (.fork (.tip 768) (.tip 7664)) (.fork (.tip 4160) (.tip 11392))) (.fork
    (.fork (.tip 2480) (.tip 9632)) (.fork (.tip 5905) (.tip 13136)))) (.fork (.fork (.fork (.tip
    1680) (.tip 8640)) (.fork (.tip 5104) (.tip 12273))) (.fork (.fork (.tip 3264) (.tip 10432))
    (.fork (.tip 6672) (.tip 13968))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    240) (.tip 14352)) (.tip 7024)) (.fork (.tip 3537) (.tip 10768))) (.fork (.fork (.tip 1969)
    (.tip 8992)) (.fork (.tip 5376) (.tip 12592)))) (.fork (.fork (.fork (.tip 1120) (.tip 8048))
    (.fork (.tip 4544) (.tip 11776))) (.fork (.fork (.tip 2768) (.tip 9984)) (.fork (.tip 6193)
    (.tip 13424))))) (.fork (.fork (.fork (.fork (.tip 640) (.tip 7536)) (.fork (.tip 4032) (.tip
    11264))) (.fork (.fork (.tip 2384) (.tip 9504)) (.fork (.tip 5824) (.tip 13041)))) (.fork (.fork
    (.fork (.tip 1584) (.tip 8512)) (.fork (.tip 5008) (.tip 12177))) (.fork (.fork (.tip 3168)
    (.tip 10352)) (.fork (.tip 6576) (.tip 13840)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 448) (.tip 14577)) (.tip 7280)) (.fork (.tip 3776) (.tip 11008))) (.fork (.fork (.tip
    2176) (.tip 9248)) (.fork (.tip 5632) (.tip 12848)))) (.fork (.fork (.fork (.tip 1376) (.tip
    8304)) (.fork (.tip 4784) (.tip 11985))) (.fork (.fork (.tip 2944) (.tip 10161)) (.fork (.tip
    6384) (.tip 13648))))) (.fork (.fork (.fork (.fork (.tip 896) (.tip 7792)) (.fork (.tip 4288)
    (.tip 11520))) (.fork (.fork (.tip 2576) (.tip 9760)) (.fork (.tip 6000) (.tip 13216)))) (.fork
    (.fork (.fork (.tip 1777) (.tip 8752)) (.fork (.tip 5201) (.tip 12368))) (.fork (.fork (.tip
    3360) (.tip 10513)) (.fork (.tip 6768) (.tip 14096))))))))))) σ)
  numSlots := 1056
  kept := Store.get step22Kept
  numPivots := 262
  pivot := Store.get step22Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 1530)) (.tip 672)) (.fork (.tip 727) (.tip 1125))) (.fork (.fork
    (.tip 183) (.tip 311)) (.fork (.tip 181) (.tip 371)))) (.fork (.fork (.fork (.tip 442) (.tip
    807)) (.fork (.tip 438) (.tip 1245))) (.fork (.fork (.tip 761) (.tip 1041)) (.fork (.tip 593)
    (.tip 427))))) (.fork (.fork (.fork (.fork (.tip 139) (.tip 738)) (.fork (.tip 340) (.tip 196)))
    (.fork (.fork (.tip 222) (.tip 692)) (.fork (.tip 64) (.tip 1395)))) (.fork (.fork (.fork (.tip
    41) (.tip 864)) (.fork (.tip 495) (.tip 1305))) (.fork (.fork (.tip 291) (.tip 1095)) (.fork
    (.tip 630) (.tip 1473)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 1563))
    (.tip 702)) (.fork (.tip 348) (.tip 368))) (.fork (.fork (.tip 201) (.tip 307)) (.fork (.tip
    537) (.tip 1365)))) (.fork (.fork (.fork (.tip 745) (.tip 831)) (.fork (.tip 468) (.tip 1278)))
    (.fork (.fork (.tip 332) (.tip 1077)) (.fork (.tip 184) (.tip 1446))))) (.fork (.fork (.fork
    (.fork (.tip 580) (.tip 777)) (.fork (.tip 211) (.tip 1215))) (.fork (.fork (.tip 449) (.tip
    1008)) (.fork (.tip 403) (.tip 1410)))) (.fork (.fork (.fork (.tip 257) (.tip 629)) (.fork (.tip
    516) (.tip 1323))) (.fork (.fork (.tip 55) (.tip 485)) (.fork (.tip 645) (.tip 1500)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 1545)) (.tip 690)) (.fork (.tip
    34) (.tip 1137))) (.fork (.fork (.tip 192) (.tip 287)) (.fork (.tip 476) (.tip 1353)))) (.fork
    (.fork (.fork (.tip 610) (.tip 819)) (.fork (.tip 295) (.tip 527))) (.fork (.fork (.tip 553)
    (.tip 1059)) (.fork (.tip 606) (.tip 752))))) (.fork (.fork (.fork (.fork (.tip 244) (.tip 753))
    (.fork (.tip 592) (.tip 370))) (.fork (.fork (.tip 237) (.tip 990)) (.fork (.tip 265) (.tip
    667)))) (.fork (.fork (.fork (.tip 50) (.tip 772)) (.fork (.tip 507) (.tip 1314))) (.fork (.fork
    (.tip 28) (.tip 1104)) (.fork (.tip 636) (.tip 1491)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 20) (.tip 1584)) (.tip 720)) (.fork (.tip 388) (.tip 226))) (.fork (.fork (.tip
    210) (.tip 760)) (.fork (.tip 260) (.tip 1380)))) (.fork (.fork (.fork (.tip 319) (.tip 846))
    (.fork (.tip 483) (.tip 1296))) (.fork (.fork (.tip 282) (.tip 568)) (.fork (.tip 621) (.tip
    1461))))) (.fork (.fork (.fork (.fork (.tip 73) (.tip 795)) (.fork (.tip 773) (.tip 700)))
    (.fork (.fork (.tip 389) (.tip 1026)) (.fork (.tip 478) (.tip 506)))) (.fork (.fork (.fork (.tip
    174) (.tip 903)) (.fork (.tip 525) (.tip 1332))) (.fork (.fork (.tip 697) (.tip 571)) (.fork
    (.tip 296) (.tip 1512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6)
    (.tip 1539)) (.tip 681)) (.fork (.tip 336) (.tip 1131))) (.fork (.fork (.tip 326) (.tip 305))
    (.fork (.tip 670) (.tip 1344)))) (.fork (.fork (.fork (.tip 416) (.tip 813)) (.fork (.tip 740)
    (.tip 493))) (.fork (.fork (.tip 261) (.tip 115)) (.fork (.tip 433) (.tip 1425))))) (.fork
    (.fork (.fork (.fork (.tip 23) (.tip 744)) (.fork (.tip 343) (.tip 160))) (.fork (.fork (.tip
    253) (.tip 661)) (.fork (.tip 570) (.tip 1404)))) (.fork (.fork (.fork (.tip 145) (.tip 870))
    (.fork (.tip 501) (.tip 227))) (.fork (.fork (.tip 14) (.tip 365)) (.fork (.tip 557) (.tip
    1482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 46) (.tip 1572)) (.tip 714)) (.fork
    (.tip 208) (.tip 223))) (.fork (.fork (.tip 551) (.tip 951)) (.fork (.tip 101) (.tip 1374))))
    (.fork (.fork (.fork (.tip 120) (.tip 837)) (.fork (.tip 477) (.tip 1290))) (.fork (.fork (.tip
    718) (.tip 341)) (.fork (.tip 596) (.tip 1452))))) (.fork (.fork (.fork (.fork (.tip 376) (.tip
    786)) (.fork (.tip 414) (.tip 619))) (.fork (.fork (.tip 328) (.tip 398)) (.fork (.tip 395)
    (.tip 655)))) (.fork (.fork (.fork (.tip 168) (.tip 894)) (.fork (.tip 472) (.tip 764))) (.fork
    (.fork (.tip 676) (.tip 766)) (.fork (.tip 654) (.tip 1506))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 21) (.tip 1554)) (.tip 696)) (.fork (.tip 29) (.tip 1149))) (.fork
    (.fork (.tip 269) (.tip 467)) (.fork (.tip 520) (.tip 1359)))) (.fork (.fork (.fork (.tip 142)
    (.tip 825)) (.fork (.tip 136) (.tip 650))) (.fork (.fork (.tip 270) (.tip 1068)) (.fork (.tip
    683) (.tip 1437))))) (.fork (.fork (.fork (.fork (.tip 56) (.tip 765)) (.fork (.tip 251) (.tip
    778))) (.fork (.fork (.tip 589) (.tip 313)) (.fork (.tip 400) (.tip 317)))) (.fork (.fork (.fork
    (.tip 159) (.tip 533)) (.fork (.tip 349) (.tip 503))) (.fork (.fork (.tip 37) (.tip 1110))
    (.fork (.tip 67) (.tip 514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 47) (.tip 71))
    (.tip 729)) (.fork (.tip 337) (.tip 1179))) (.fork (.fork (.tip 707) (.tip 187)) (.fork (.tip
    262) (.tip 1386)))) (.fork (.fork (.fork (.tip 413) (.tip 855)) (.fork (.tip 489) (.tip 637)))
    (.fork (.fork (.tip 131) (.tip 482)) (.fork (.tip 562) (.tip 127))))) (.fork (.fork (.fork
    (.fork (.tip 247) (.tip 801)) (.fork (.tip 429) (.tip 622))) (.fork (.fork (.tip 252) (.tip
    439)) (.fork (.tip 538) (.tip 1416)))) (.fork (.fork (.fork (.tip 446) (.tip 304)) (.fork (.tip
    531) (.tip 649))) (.fork (.fork (.tip 327) (.tip 191)) (.fork (.tip 85) (.tip 1521)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 1536)) (.tip 675))
    (.fork (.tip 333) (.tip 1128))) (.fork (.fork (.tip 179) (.tip 921)) (.fork (.tip 182) (.tip
    694)))) (.fork (.fork (.fork (.tip 90) (.tip 810)) (.fork (.tip 572) (.tip 1251))) (.fork (.fork
    (.tip 466) (.tip 541)) (.fork (.tip 594) (.tip 1422))))) (.fork (.fork (.fork (.fork (.tip 48)
    (.tip 741)) (.fork (.tip 378) (.tip 43))) (.fork (.fork (.tip 228) (.tip 978)) (.fork (.tip 106)
    (.tip 1398)))) (.fork (.fork (.fork (.tip 147) (.tip 867)) (.fork (.tip 498) (.tip 1308)))
    (.fork (.fork (.tip 13) (.tip 364)) (.fork (.tip 633) (.tip 206)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 2) (.tip 1566)) (.tip 708)) (.fork (.tip 53) (.tip 88))) (.fork
    (.fork (.tip 197) (.tip 361)) (.fork (.tip 437) (.tip 1371)))) (.fork (.fork (.fork (.tip 532)
    (.tip 834)) (.fork (.tip 86) (.tip 1284))) (.fork (.fork (.tip 279) (.tip 1080)) (.fork (.tip
    185) (.tip 1449))))) (.fork (.fork (.fork (.fork (.tip 169) (.tip 780)) (.fork (.tip 408) (.tip
    1221))) (.fork (.fork (.tip 463) (.tip 1014)) (.fork (.tip 579) (.tip 233)))) (.fork (.fork
    (.fork (.tip 586) (.tip 888)) (.fork (.tip 83) (.tip 638))) (.fork (.fork (.tip 334) (.tip
    1116)) (.fork (.tip 293) (.tip 1503))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 18) (.tip 1548)) (.tip 693)) (.fork (.tip 342) (.tip 1143))) (.fork (.fork (.tip 195)
    (.tip 674)) (.fork (.tip 217) (.tip 1356)))) (.fork (.fork (.fork (.tip 102) (.tip 822)) (.fork
    (.tip 346) (.tip 601))) (.fork (.fork (.tip 267) (.tip 1065)) (.fork (.tip 609) (.tip 373)))))
    (.fork (.fork (.fork (.fork (.tip 57) (.tip 759)) (.fork (.tip 461) (.tip 530))) (.fork (.fork
    (.tip 779) (.tip 523)) (.fork (.tip 576) (.tip 316)))) (.fork (.fork (.fork (.tip 322) (.tip
    876)) (.fork (.tip 17) (.tip 502))) (.fork (.fork (.tip 306) (.tip 602)) (.fork (.tip 320) (.tip
    524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 1587)) (.tip 726)) (.fork
    (.tip 391) (.tip 490))) (.fork (.fork (.tip 213) (.tip 736)) (.fork (.tip 473) (.tip 1383))))
    (.fork (.fork (.fork (.tip 91) (.tip 849)) (.fork (.tip 486) (.tip 224))) (.fork (.fork (.tip
    130) (.tip 569)) (.fork (.tip 704) (.tip 542))))) (.fork (.fork (.fork (.fork (.tip 49) (.tip
    798)) (.fork (.tip 599) (.tip 703))) (.fork (.fork (.tip 286) (.tip 751)) (.fork (.tip 479)
    (.tip 781)))) (.fork (.fork (.fork (.tip 62) (.tip 909)) (.fork (.tip 578) (.tip 161))) (.fork
    (.fork (.tip 324) (.tip 190)) (.fork (.tip 663) (.tip 1515)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 9) (.tip 1542)) (.tip 687)) (.fork (.tip 584) (.tip 1134)))
    (.fork (.fork (.tip 625) (.tip 302)) (.fork (.tip 475) (.tip 1347)))) (.fork (.fork (.fork (.tip
    380) (.tip 816)) (.fork (.tip 518) (.tip 425))) (.fork (.fork (.tip 188) (.tip 1053)) (.fork
    (.tip 600) (.tip 1431))))) (.fork (.fork (.fork (.fork (.tip 242) (.tip 747)) (.fork (.tip 556)
    (.tip 229))) (.fork (.fork (.tip 234) (.tip 310)) (.fork (.tip 308) (.tip 203)))) (.fork (.fork
    (.fork (.tip 153) (.tip 611)) (.fork (.tip 504) (.tip 526))) (.fork (.fork (.tip 7) (.tip 1101))
    (.fork (.tip 739) (.tip 1485)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip
    1578)) (.tip 717)) (.fork (.tip 178) (.tip 271))) (.fork (.fork (.tip 712) (.tip 122)) (.fork
    (.tip 350) (.tip 1377)))) (.fork (.fork (.fork (.tip 457) (.tip 843)) (.fork (.tip 709) (.tip
    199))) (.fork (.fork (.tip 719) (.tip 1086)) (.fork (.tip 112) (.tip 1455))))) (.fork (.fork
    (.fork (.fork (.tip 583) (.tip 792)) (.fork (.tip 770) (.tip 200))) (.fork (.fork (.tip 246)
    (.tip 218)) (.fork (.tip 109) (.tip 1413)))) (.fork (.fork (.fork (.tip 171) (.tip 682)) (.fork
    (.tip 522) (.tip 121))) (.fork (.fork (.tip 677) (.tip 767)) (.fork (.tip 657) (.tip 1509)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 1557)) (.tip 699)) (.fork (.tip
    175) (.tip 1155))) (.fork (.fork (.tip 250) (.tip 554)) (.fork (.tip 521) (.tip 1362)))) (.fork
    (.fork (.fork (.tip 383) (.tip 828)) (.fork (.tip 462) (.tip 1272))) (.fork (.fork (.tip 273)
    (.tip 353)) (.fork (.tip 595) (.tip 1440))))) (.fork (.fork (.fork (.fork (.tip 140) (.tip 771))
    (.fork (.tip 399) (.tip 1209))) (.fork (.fork (.tip 448) (.tip 1002)) (.fork (.tip 401) (.tip
    604)))) (.fork (.fork (.fork (.tip 162) (.tip 560)) (.fork (.tip 513) (.tip 688))) (.fork (.fork
    (.tip 52) (.tip 484)) (.fork (.tip 642) (.tip 1497)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 239) (.tip 1593)) (.tip 732)) (.fork (.tip 369) (.tip 274))) (.fork (.fork (.tip
    755) (.tip 969)) (.fork (.tip 561) (.tip 1392)))) (.fork (.fork (.fork (.tip 138) (.tip 861))
    (.fork (.tip 492) (.tip 499))) (.fork (.fork (.tip 148) (.tip 157)) (.fork (.tip 627) (.tip
    1467))))) (.fork (.fork (.fork (.fork (.tip 280) (.tip 804)) (.fork (.tip 292) (.tip 497)))
    (.fork (.fork (.tip 255) (.tip 536)) (.fork (.tip 585) (.tip 494)))) (.fork (.fork (.fork (.tip
    325) (.tip 915)) (.fork (.tip 151) (.tip 1338))) (.fork (.fork (.tip 377) (.tip 118)) (.fork
    (.tip 669) (.tip 1527)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 1) (.tip 1533)) (.tip 356)) (.fork (.tip 644) (.tip 77))) (.fork (.fork (.tip 283)
    (.tip 918)) (.fork (.tip 214) (.tip 1341)))) (.fork (.fork (.fork (.tip 248) (.tip 176)) (.fork
    (.tip 441) (.tip 1248))) (.fork (.fork (.tip 258) (.tip 1044)) (.fork (.tip 591) (.tip 509)))))
    (.fork (.fork (.fork (.fork (.tip 11) (.tip 110)) (.fork (.tip 375) (.tip 1188))) (.fork (.fork
    (.tip 225) (.tip 975)) (.fork (.tip 567) (.tip 124)))) (.fork (.fork (.fork (.tip 144) (.tip
    418)) (.fork (.tip 82) (.tip 500))) (.fork (.fork (.tip 149) (.tip 158)) (.fork (.tip 563) (.tip
    1476)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 656)) (.tip 705)) (.fork
    (.tip 289) (.tip 1161))) (.fork (.fork (.tip 550) (.tip 945)) (.fork (.tip 540) (.tip 1368))))
    (.fork (.fork (.fork (.tip 114) (.tip 335)) (.fork (.tip 471) (.tip 1281))) (.fork (.fork (.tip
    784) (.tip 617)) (.fork (.tip 154) (.tip 205))))) (.fork (.fork (.fork (.fork (.tip 66) (.tip
    443)) (.fork (.tip 405) (.tip 1218))) (.fork (.fork (.tip 240) (.tip 1011)) (.fork (.tip 221)
    (.tip 607)))) (.fork (.fork (.fork (.tip 165) (.tip 885)) (.fork (.tip 259) (.tip 763))) (.fork
    (.fork (.tip 318) (.tip 721)) (.fork (.tip 648) (.tip 668))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 15) (.tip 512)) (.tip 359)) (.fork (.tip 8) (.tip 1140))) (.fork
    (.fork (.tip 626) (.tip 933)) (.fork (.tip 298) (.tip 640)))) (.fork (.fork (.fork (.tip 99)
    (.tip 415)) (.fork (.tip 453) (.tip 1263))) (.fork (.fork (.tip 338) (.tip 1062)) (.fork (.tip
    434) (.tip 1434))))) (.fork (.fork (.fork (.fork (.tip 134) (.tip 756)) (.fork (.tip 390) (.tip
    1200))) (.fork (.fork (.tip 748) (.tip 993)) (.fork (.tip 419) (.tip 653)))) (.fork (.fork
    (.fork (.tip 156) (.tip 746)) (.fork (.tip 100) (.tip 1317))) (.fork (.fork (.tip 303) (.tip
    1107)) (.fork (.tip 412) (.tip 430)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 36)
    (.tip 70)) (.tip 723)) (.fork (.tip 360) (.tip 1173))) (.fork (.fork (.tip 713) (.tip 960))
    (.fork (.tip 552) (.tip 505)))) (.fork (.fork (.fork (.tip 129) (.tip 689)) (.fork (.tip 710)
    (.tip 496))) (.fork (.fork (.tip 386) (.tip 481)) (.fork (.tip 757) (.tip 166))))) (.fork (.fork
    (.fork (.fork (.tip 78) (.tip 146)) (.fork (.tip 423) (.tip 1233))) (.fork (.fork (.tip 249)
    (.tip 1029)) (.fork (.tip 409) (.tip 775)))) (.fork (.fork (.fork (.tip 445) (.tip 906)) (.fork
    (.tip 397) (.tip 529))) (.fork (.fork (.tip 170) (.tip 488)) (.fork (.tip 660) (.tip 236))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 574) (.tip 128)) (.tip 684))
    (.fork (.tip 469) (.tip 695))) (.fork (.fork (.tip 189) (.tip 927)) (.fork (.tip 455) (.tip
    202)))) (.fork (.fork (.fork (.tip 93) (.tip 59)) (.fork (.tip 447) (.tip 1257))) (.fork (.fork
    (.tip 382) (.tip 1050)) (.fork (.tip 458) (.tip 1428))))) (.fork (.fork (.fork (.fork (.tip 51)
    (.tip 539)) (.fork (.tip 384) (.tip 1194))) (.fork (.fork (.tip 212) (.tip 984)) (.fork (.tip
    355) (.tip 163)))) (.fork (.fork (.fork (.tip 74) (.tip 769)) (.fork (.tip 97) (.tip 1311)))
    (.fork (.fork (.tip 297) (.tip 421)) (.fork (.tip 733) (.tip 125)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 5) (.tip 1575)) (.tip 155)) (.fork (.tip 354) (.tip 1167))) (.fork
    (.fork (.tip 207) (.tip 954)) (.fork (.tip 546) (.tip 643)))) (.fork (.fork (.fork (.tip 123)
    (.tip 840)) (.fork (.tip 480) (.tip 1293))) (.fork (.fork (.tip 658) (.tip 730)) (.fork (.tip
    618) (.tip 470))))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 789)) (.fork (.tip 417) (.tip
    1227))) (.fork (.fork (.tip 464) (.tip 1020)) (.fork (.tip 406) (.tip 545)))) (.fork (.fork
    (.fork (.tip 614) (.tip 897)) (.fork (.tip 98) (.tip 1329))) (.fork (.fork (.tip 628) (.tip
    1119)) (.fork (.tip 137) (.tip 749))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    19) (.tip 431)) (.tip 635)) (.fork (.tip 345) (.tip 1152))) (.fork (.fork (.tip 198) (.tip 939))
    (.fork (.tip 535) (.tip 706)))) (.fork (.fork (.fork (.tip 108) (.tip 152)) (.fork (.tip 459)
    (.tip 1269))) (.fork (.fork (.tip 331) (.tip 1071)) (.fork (.tip 612) (.tip 632))))) (.fork
    (.fork (.fork (.fork (.tip 60) (.tip 768)) (.fork (.tip 396) (.tip 1206))) (.fork (.fork (.tip
    716) (.tip 999)) (.fork (.tip 358) (.tip 724)))) (.fork (.fork (.fork (.tip 323) (.tip 879))
    (.fork (.tip 80) (.tip 1320))) (.fork (.fork (.tip 312) (.tip 686)) (.fork (.tip 92) (.tip
    314)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 31)) (.tip 68)) (.fork (.tip
    366) (.tip 1182))) (.fork (.fork (.tip 216) (.tip 966)) (.fork (.tip 558) (.tip 1389)))) (.fork
    (.fork (.fork (.tip 135) (.tip 858)) (.fork (.tip 79) (.tip 1302))) (.fork (.fork (.tip 285)
    (.tip 1092)) (.fork (.tip 623) (.tip 116))))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 245))
    (.fork (.tip 432) (.tip 1239))) (.fork (.fork (.tip 452) (.tip 1035)) (.fork (.tip 566) (.tip
    511)))) (.fork (.fork (.fork (.tip 180) (.tip 662)) (.fork (.tip 103) (.tip 230))) (.fork (.fork
    (.tip 631) (.tip 193)) (.fork (.tip 347) (.tip 1524))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 4) (.tip 167)) (.tip 678)) (.fork (.tip 728) (.tip 119)))
    (.fork (.fork (.tip 186) (.tip 924)) (.fork (.tip 454) (.tip 344)))) (.fork (.fork (.fork (.tip
    379) (.tip 268)) (.fork (.tip 444) (.tip 1254))) (.fork (.fork (.tip 737) (.tip 1047)) (.fork
    (.tip 597) (.tip 428))))) (.fork (.fork (.fork (.fork (.tip 241) (.tip 410)) (.fork (.tip 381)
    (.tip 1191))) (.fork (.fork (.tip 231) (.tip 981)) (.fork (.tip 65) (.tip 1401)))) (.fork (.fork
    (.fork (.tip 150) (.tip 671)) (.fork (.tip 256) (.tip 424))) (.fork (.fork (.tip 294) (.tip
    1098)) (.fork (.tip 301) (.tip 1479)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30)
    (.tip 1569)) (.tip 711)) (.fork (.tip 351) (.tip 1164))) (.fork (.fork (.tip 204) (.tip 948))
    (.fork (.tip 543) (.tip 232)))) (.fork (.fork (.fork (.tip 117) (.tip 679)) (.fork (.tip 474)
    (.tip 1287))) (.fork (.fork (.tip 785) (.tip 1083)) (.fork (.tip 615) (.tip 374))))) (.fork
    (.fork (.fork (.fork (.tip 69) (.tip 783)) (.fork (.tip 411) (.tip 1224))) (.fork (.fork (.tip
    243) (.tip 1017)) (.fork (.tip 634) (.tip 544)))) (.fork (.fork (.fork (.tip 281) (.tip 891))
    (.fork (.tip 519) (.tip 1326))) (.fork (.fork (.tip 581) (.tip 722)) (.fork (.tip 651) (.tip
    605))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 1551)) (.tip 404))
    (.fork (.tip 58) (.tip 1146))) (.fork (.fork (.tip 460) (.tip 936)) (.fork (.tip 299) (.tip
    665)))) (.fork (.fork (.fork (.tip 105) (.tip 290)) (.fork (.tip 456) (.tip 1266))) (.fork
    (.fork (.tip 616) (.tip 362)) (.fork (.tip 646) (.tip 440))))) (.fork (.fork (.fork (.fork (.tip
    277) (.tip 762)) (.fork (.tip 393) (.tip 1203))) (.fork (.fork (.tip 715) (.tip 996)) (.fork
    (.tip 266) (.tip 235)))) (.fork (.fork (.fork (.tip 95) (.tip 598)) (.fork (.tip 510) (.tip
    664))) (.fork (.fork (.tip 309) (.tip 685)) (.fork (.tip 639) (.tip 1494)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 39) (.tip 1590)) (.tip 329)) (.fork (.tip 363) (.tip 1176)))
    (.fork (.fork (.tip 754) (.tip 963)) (.fork (.tip 555) (.tip 508)))) (.fork (.fork (.fork (.tip
    132) (.tip 852)) (.fork (.tip 16) (.tip 1299))) (.fork (.fork (.tip 76) (.tip 1089)) (.fork
    (.tip 624) (.tip 1464))))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 173)) (.fork (.tip 426)
    (.tip 1236))) (.fork (.fork (.tip 392) (.tip 1032)) (.fork (.tip 582) (.tip 776)))) (.fork
    (.fork (.fork (.tip 177) (.tip 912)) (.fork (.tip 528) (.tip 1335))) (.fork (.fork (.tip 698)
    (.tip 1122)) (.fork (.tip 666) (.tip 1518)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 577) (.tip 782)) (.tip 515)) (.fork (.tip 339) (.tip 367))) (.fork (.fork
    (.tip 491) (.tip 930)) (.fork (.tip 559) (.tip 1350)))) (.fork (.fork (.fork (.tip 96) (.tip
    278)) (.fork (.tip 450) (.tip 1260))) (.fork (.fork (.tip 264) (.tip 1056)) (.fork (.tip 603)
    (.tip 547))))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 750)) (.fork (.tip 387) (.tip 1197)))
    (.fork (.fork (.tip 254) (.tip 987)) (.fork (.tip 573) (.tip 1407)))) (.fork (.fork (.fork (.tip
    172) (.tip 873)) (.fork (.tip 61) (.tip 275))) (.fork (.fork (.tip 300) (.tip 422)) (.fork (.tip
    734) (.tip 1488)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 238) (.tip 1581)) (.tip
    113)) (.fork (.tip 357) (.tip 1170))) (.fork (.fork (.tip 641) (.tip 957)) (.fork (.tip 549)
    (.tip 608)))) (.fork (.fork (.fork (.tip 126) (.tip 284)) (.fork (.tip 620) (.tip 89))) (.fork
    (.fork (.tip 385) (.tip 731)) (.fork (.tip 143) (.tip 1458))))) (.fork (.fork (.fork (.fork
    (.tip 75) (.tip 133)) (.fork (.tip 420) (.tip 1230))) (.fork (.fork (.tip 451) (.tip 1023))
    (.fork (.tip 407) (.tip 742)))) (.fork (.fork (.fork (.tip 587) (.tip 900)) (.fork (.tip 352)
    (.tip 44))) (.fork (.fork (.tip 321) (.tip 487)) (.fork (.tip 40) (.tip 590))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 1560)) (.tip 647)) (.fork (.tip 38) (.tip
    1158))) (.fork (.fork (.tip 575) (.tip 942)) (.fork (.tip 534) (.tip 652)))) (.fork (.fork
    (.fork (.tip 111) (.tip 215)) (.fork (.tip 465) (.tip 1275))) (.fork (.fork (.tip 276) (.tip
    1074)) (.fork (.tip 680) (.tip 1443))))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 774))
    (.fork (.tip 402) (.tip 1212))) (.fork (.fork (.tip 517) (.tip 1005)) (.fork (.tip 220) (.tip
    725)))) (.fork (.fork (.fork (.tip 613) (.tip 882)) (.fork (.tip 394) (.tip 701))) (.fork (.fork
    (.tip 315) (.tip 1113)) (.fork (.tip 659) (.tip 164)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 45) (.tip 32)) (.tip 735)) (.fork (.tip 372) (.tip 1185))) (.fork (.fork (.tip 219)
    (.tip 972)) (.fork (.tip 564) (.tip 548)))) (.fork (.fork (.fork (.tip 141) (.tip 565)) (.fork
    (.tip 94) (.tip 272))) (.fork (.fork (.tip 288) (.tip 263)) (.fork (.tip 758) (.tip 1470)))))
    (.fork (.fork (.fork (.fork (.tip 87) (.tip 35)) (.fork (.tip 435) (.tip 1242))) (.fork (.fork
    (.tip 673) (.tip 1038)) (.fork (.tip 588) (.tip 1419)))) (.fork (.fork (.fork (.tip 209) (.tip
    436)) (.fork (.tip 104) (.tip 691))) (.fork (.fork (.tip 330) (.tip 194)) (.fork (.tip 107)
    (.tip 743))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x355a3964855194393ab4daf2acc710])) (.tip ([0x355a3962d54e542f3b18db32b20710])))
    (.fork (.tip ([0x355a3962d54e54483accdc62abc710])) (.tip ([0x355a3963954bd4483accdc62ab4710]))))
    (.fork (.fork (.tip ([0x355a3964854e542f3b18db32ab4710])) (.tip
    ([0x355a3963954bd4463b20db32ab4710]))) (.fork (.tip ([0x355a3964654e54483accdaf2ab4710])) (.tip
    ([0x355a3962d54e54483b18db32abc710]))))) (.fork (.fork (.fork (.tip
    ([0x355a3963954b54483accdaf2b18710])) (.tip ([0x355a3963954b54483accdc62abc710]))) (.fork (.tip
    ([0x355a3964854e54463abcdb32ab4710])) (.tip ([0x355a3964854e54333b18daf2ab4710])))) (.fork
    (.fork (.tip ([0x355a3964854b54393b18db32abc710])) (.tip ([0x355a3963954b54483accdc62abc710])))
    (.tip ([0x355a3963954b54483accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964654b54483accdaf2ae4710])) (.tip ([0x355a3964854e542f3b18db32ab4710]))) (.fork (.tip
    ([0x355a3962d54e54483accdc62abc710])) (.tip ([0x355a3964854b54333b18db92abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542f3accdc62ab4710])) (.tip ([0x355a3963354bd4463b20db92ab4710])))
    (.tip ([0x355a3964854e542f3accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963354b54483b18daf2ae4710])) (.tip ([0x355a3963954b54483b18daf2acc710]))) (.fork (.tip
    ([0x355a3964654b54483ae4daf2acc710])) (.tip ([0x355a3964654b54483ae4db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542d3b18db32abc710])) (.tip ([0x355a3962d54e54463accdc82abc710])))
    (.tip ([0x355a3964854b54333b18daf2ae4710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964855194393accdaf2ab4710])) (.tip ([0x355a3963955214463accdaf2ab4710]))) (.fork (.tip
    ([0x355a3962d54e54483b18db32abc710])) (.tip ([0x355a3962d54e54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3962f54e54483accdc62ab4710])) (.tip ([0x355a3962f54e54463b20db32ab4710])))
    (.tip ([0x355a3963954b542f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0x355a3962d54e54483accdaf2b18710])) (.tip ([0x355a3963954b54483abcdb32b18710]))) (.fork (.tip
    ([0x355a3964854b542f3b18db32ae4710])) (.tip ([0x355a3963354e54483b18daf2ab4710])))) (.fork
    (.fork (.tip ([0x355a3963955214333b18daf2ab4710])) (.tip ([0x355a3962d54e54483b18db32abc710])))
    (.tip ([0x355a3963954b54483accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e542d3b18daf2acc710])) (.tip ([0x355a3962f54b54483accdc62ae4710]))) (.fork (.tip
    ([0x355a3963954b54463b20daf2acc710])) (.tip ([0x355a3964854bd4333b18db92ab4710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3962d54e54463b20db32abc710])))
    (.tip ([0x355a3964654e54483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a39639552142f3b18db32ab4710])) (.tip ([0x355a3964854e54463accdaf2ab4710]))) (.fork (.tip
    ([0x355a3964654e54483abcdb32ab4710])) (.tip ([0x355a3963354b54483b18db92abc710])))) (.fork
    (.fork (.tip ([0x355a3962d54e54463accdc82abc710])) (.tip ([0x355a3964854bd4463ae4db32ab4710])))
    (.tip ([0x355a3964854b54463abcdb32ae4710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854b54393abcdb32b18710])) (.tip ([0x355a3962d54e54483abcdb32b18710]))) (.fork (.tip
    ([0x355a3964854b54463accdb92abc710])) (.tip ([0x355a3964654b54483ae4db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854b542f3accdc62ae4710])) (.tip ([0x355a3963954bd4463accdc82ab4710])))
    (.fork (.tip ([0x355a3964654e54483accdaf2ab4710])) (.tip
    ([0x355a3963954b54333b18dc82abc710]))))) (.fork (.fork (.fork (.tip
    ([0x355a39639552142d3accdaf2b18710])) (.tip ([0x355a39639552142d3b18db32abc710]))) (.fork (.tip
    ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3962d54e54333b18daf2b20710])))) (.fork
    (.fork (.tip ([0x355a3964654e54483accdaf2ab4710])) (.tip ([0x355a3964854e542d3b18db32abc710])))
    (.tip ([0x355a3964654e54483ab4db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964654e54483accdad2abc710])) (.tip ([0x355a3962d54e542f3b18db32b20710]))) (.fork (.tip
    ([0x355a3963954b54483b18daf2acc710])) (.tip ([0x355a3964654bd4483ae4db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463accdad2abc710])) (.tip ([0x355a3964854b54463ae4db32abc710])))
    (.tip ([0x355a3963954cd4483b18dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963954b54463accdaf2b20710])) (.tip ([0x355a3962d54e542f3b18db32b20710]))) (.fork (.tip
    ([0x355a3964654b54483abcdb32ae4710])) (.tip ([0x355a3962d54e54483accdc62abc710])))) (.fork
    (.fork (.tip ([0x355a3962d54e54483accdc62abc710])) (.tip ([0x355a3963954bd4483b18db32ab4710])))
    (.tip ([0x355a3964854e542d3abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963955194483accdad2abc710])) (.tip ([0x355a3963954b54463accdaf2b20710]))) (.fork (.tip
    ([0x355a3964854e54463accdad2abc710])) (.tip ([0x355a3964854e54333b18dad2abc710])))) (.fork
    (.fork (.tip ([0x355a3962f54e54483accdc62ab4710])) (.tip ([0x355a3963354b54463b20db92abc710])))
    (.tip ([0x355a3964654e54483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3962d54e542f3accdc62b20710])) (.tip ([0x355a3964854b54393b18daf2acc710]))) (.fork (.tip
    ([0x355a3964854cd4463ae4dad2abc710])) (.tip ([0x355a3963955214333b18daf2ab4710])))) (.fork
    (.fork (.tip ([0x355a3964855194393abcdb32ab4710])) (.tip ([0x355a3963954b54463b20db32abc710])))
    (.tip ([0x355a3962d54e54463accdaf2b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3964854b54393accdc62abc710]))) (.fork (.tip
    ([0x355a3962d54e54483b18daf2acc710])) (.tip ([0x355a3963954bd4483b18db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3962f54e54463accdc82ab4710])) (.tip ([0x355a3963954b54463accdc82abc710])))
    (.tip ([0x355a3964654e54483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963955214463abcdb32ab4710])) (.tip ([0x355a3963954b54463abcdb32b20710]))) (.fork (.tip
    ([0x355a3964854b54463accdaf2ae4710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3963955214463ab4db32abc710])) (.tip ([0x355a3964854e542f3b18db32ab4710])))
    (.tip ([0x355a3962d54e54483accdaf2b18710])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x355a39639552142d3abcdb32b18710])) (.tip ([0x355a3963954b54483abcdb32b18710])))
    (.fork (.tip ([0x355a3964854e54463accdad2abc710])) (.tip ([0x355a3963954bd4463accdc82ab4710]))))
    (.fork (.fork (.tip ([0x355a3962f54e54483b18db32ab4710])) (.tip
    ([0x355a3963954bd4463b20db32ab4710]))) (.fork (.tip ([0x355a3963955194483accdaf2ab4710])) (.tip
    ([0x355a3963954b54333b18dc82abc710]))))) (.fork (.fork (.fork (.tip
    ([0x355a3963954b542f3accdc62b20710])) (.tip ([0x355a3964854b54393b18db32abc710]))) (.fork (.tip
    ([0x355a3964855194393accdaf2ab4710])) (.tip ([0x355a3963954b54333b18daf2b20710])))) (.fork
    (.fork (.tip ([0x355a3963955214463ab4db32abc710])) (.tip ([0x355a3962d54e54333b18dc82abc710])))
    (.tip ([0x355a3964654e54483accdad2abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964654e54483abcdb32ab4710])) (.tip ([0x355a3963954b542f3b18db32b20710]))) (.fork (.tip
    ([0x355a3962f54b54333b18dc82ae4710])) (.tip ([0x355a3963955214333b18dad2abc710])))) (.fork
    (.fork (.tip ([0x355a39639552142f3accdc62ab4710])) (.tip ([0x355a3963954b54483b18db32abc710])))
    (.tip ([0x355a3962f54e54483accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963955214463accdaf2ab4710])) (.tip ([0x355a3962d54e54483b18daf2acc710]))) (.fork (.tip
    ([0x355a3963954cd4483b18daf2ab4710])) (.tip ([0x355a3963954b54483accdc62abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542d3accdc62abc710])) (.tip ([0x355a3963954b54463accdc82abc710])))
    (.tip ([0x355a3962d54e54333b18daf2b20710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963955214463accdaf2ab4710])) (.tip ([0x355a3962d54e54463accdaf2b20710]))) (.fork (.tip
    ([0x355a3964854e542d3accdc62abc710])) (.tip ([0x355a3964654b54483accdb92abc710])))) (.fork
    (.fork (.tip ([0x355a3963954bd4483accdc62ab4710])) (.tip ([0x355a3962f54b54463b20db32ae4710])))
    (.tip ([0x355a3962f54e54483b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963954b542f3accdc62b20710])) (.tip ([0x355a3963954b54463abcdb32b20710]))) (.fork (.tip
    ([0x355a3964854cd4393b18dad2abc710])) (.tip ([0x355a3964854b54333b18daf2ae4710])))) (.fork
    (.fork (.tip ([0x355a3964854b54333b18daf2ae4710])) (.tip ([0x355a3963954b54483b18db32abc710])))
    (.tip ([0x355a3964854b54463accdaf2ae4710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e542d3accdaf2b18710])) (.tip ([0x355a3964854b54463ae4daf2acc710]))) (.fork (.tip
    ([0x355a3964854cd4393b18daf2ab4710])) (.tip ([0x355a3963354bd4483b18db92ab4710])))) (.fork
    (.fork (.tip ([0x355a3963954bd4463b20db32ab4710])) (.tip ([0x355a3963954b54483accdc62abc710])))
    (.tip ([0x355a3963354e54483b18dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463abcdb32ab4710])) (.tip ([0x355a3963955214463abcdb32ab4710]))) (.fork (.tip
    ([0x355a3963955194483abcdb32ab4710])) (.tip ([0x355a3963354e54483b18dad2abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463ab4db32abc710])) (.tip ([0x355a3963954b54463b20db32abc710])))
    (.tip ([0x355a3964854b54393accdaf2b18710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963955214463ab4daf2acc710])) (.tip ([0x355a3964854e54463accdaf2ab4710]))) (.fork (.tip
    ([0x355a3963954b54463accdc82abc710])) (.tip ([0x355a3964854e542d3b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542f3accdc62ab4710])) (.tip ([0x355a3962f54e54463accdc82ab4710])))
    (.fork (.tip ([0x355a39639552142f3b18db32ab4710])) (.tip
    ([0x355a3962f54e54333b18dc82ab4710]))))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e542d3accdaf2b18710])) (.tip ([0x355a3962d54e54483b18db32abc710]))) (.fork (.tip
    ([0x355a3964854cd4393b18daf2ab4710])) (.tip ([0x355a3963354b54483b18daf2ae4710])))) (.fork
    (.fork (.tip ([0x355a3964854e54333b18daf2ab4710])) (.tip ([0x355a39639552142d3b18db32abc710])))
    (.tip ([0x355a3963955194483ab4db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963955214333b18dad2abc710])) (.tip ([0x355a3962d54e542f3accdc62b20710]))) (.fork (.tip
    ([0x355a3964854b54463ae4daf2acc710])) (.tip ([0x355a3964654bd4483accdb92ab4710])))) (.fork
    (.fork (.tip ([0x355a3963354e54463b20daf2ab4710])) (.tip ([0x355a3964854b54463ae4db32abc710])))
    (.tip ([0x355a3964654b54483ae4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963354b54463b20daf2ae4710])) (.tip ([0x355a3964854cd4463ae4daf2ab4710]))) (.fork (.tip
    ([0x355a3963955194483accdaf2ab4710])) (.tip ([0x355a3962d54e54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3963955214463accdad2abc710])) (.tip ([0x355a3962f54e54483b18db32ab4710])))
    (.tip ([0x355a3963954b54483abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3964854b54463accdaf2ae4710]))) (.fork (.tip
    ([0x355a3963954b54483accdc62abc710])) (.tip ([0x355a3963354b54483b18db92abc710])))) (.fork
    (.fork (.tip ([0x355a39639552142f3accdc62ab4710])) (.tip ([0x355a3963954b54463b20db32abc710])))
    (.tip ([0x355a3964854e54463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963955214333b18daf2ab4710])) (.tip ([0x355a3964854e542d3b18daf2acc710]))) (.fork (.tip
    ([0x355a3964854e54463ab4db32abc710])) (.tip ([0x355a3962f54e54483b18db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463abcdb32ab4710])) (.tip ([0x355a3964854b54463accdb92abc710])))
    (.tip ([0x355a3963954b54483b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3962d54e54463abcdb32b20710])) (.tip ([0x355a3964854e542d3accdc62abc710]))) (.fork (.tip
    ([0x355a3963954cd4463b20daf2ab4710])) (.tip ([0x355a3962f54b54483b18db32ae4710])))) (.fork
    (.fork (.tip ([0x355a3964855194393ab4db32abc710])) (.tip ([0x355a3962d54e54483accdc62abc710])))
    (.tip ([0x355a3963955194483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3962f54e54463b20db32ab4710])) (.tip ([0x355a3964854b54463abcdb32ae4710]))) (.fork (.tip
    ([0x355a3963954b54463accdaf2b20710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542d3accdc62abc710])) (.tip ([0x355a3963954b54483b18db32abc710])))
    (.tip ([0x355a3963954b54483accdaf2b18710]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x355a3963955194483ab4daf2acc710])) (.tip
    ([0x355a3964654b54483abcdb32ae4710]))) (.fork (.tip ([0x355a3964854e54463accdad2abc710])) (.tip
    ([0x355a3964854bd4463accdb92ab4710])))) (.fork (.fork (.tip
    ([0x355a3964854b542f3b18db32ae4710])) (.tip ([0x355a3962f54e54463b20db32ab4710]))) (.fork (.tip
    ([0x355a3964654e54483accdaf2ab4710])) (.tip ([0x355a3963954b54333b18dc82abc710]))))) (.fork
    (.fork (.fork (.tip ([0x355a3962d54e54483accdaf2b18710])) (.tip
    ([0x355a3963954b54463accdc82abc710]))) (.fork (.tip ([0x355a3964854b54463abcdb32ae4710])) (.tip
    ([0x355a3963955214333b18daf2ab4710])))) (.fork (.fork (.tip
    ([0x355a3964854e54463ab4db32abc710])) (.tip ([0x355a3963954b54333b18dc82abc710]))) (.tip
    ([0x355a3962d54e54483accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54333b18daf2ab4710])) (.tip ([0x355a39639552142f3b18db32ab4710]))) (.fork (.tip
    ([0x355a3962f54e54333b18dc82ab4710])) (.tip ([0x355a3964854e54333b18dad2abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542f3accdc62ab4710])) (.tip ([0x355a3964854b54393b18db32abc710])))
    (.tip ([0x355a3962d54e542f3accdc62b20710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3963954b54483b18daf2acc710]))) (.fork (.tip
    ([0x355a3964654cd4483ae4daf2ab4710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a39639552142d3b18db32abc710])) (.tip ([0x355a3962d54e54463accdc82abc710])))
    (.tip ([0x355a3963954b54333b18daf2b20710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963955194483accdaf2ab4710])) (.tip ([0x355a3963954b54463accdaf2b20710]))) (.fork (.tip
    ([0x355a3963954b54483accdc62abc710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3962f54e54483accdc62ab4710])) (.tip ([0x355a3963954b54463b20db32abc710])))
    (.tip ([0x355a3964854e542f3b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3962d54e54463accdaf2b20710])) (.tip ([0x355a3963954b54463abcdb32b20710]))) (.fork (.tip
    ([0x355a3963954b542f3b18db32b20710])) (.tip ([0x355a3963954cd4483b18daf2ab4710])))) (.fork
    (.fork (.tip ([0x355a3964854e54333b18daf2ab4710])) (.tip ([0x355a3963954b54483b18db32abc710])))
    (.tip ([0x355a3962d54e54483accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a39639552142d3b18daf2acc710])) (.tip ([0x355a3963954b54483b18daf2acc710]))) (.fork (.tip
    ([0x355a3962d54e54463b20daf2acc710])) (.tip ([0x355a3963954bd4333b18dc82ab4710])))) (.fork
    (.fork (.tip ([0x355a3963955214463accdaf2ab4710])) (.tip ([0x355a3964854b54393accdc62abc710])))
    (.tip ([0x355a3963955194483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854b542f3b18db32ae4710])) (.tip ([0x355a3963955214463accdaf2ab4710]))) (.fork (.tip
    ([0x355a3963955194483abcdb32ab4710])) (.tip ([0x355a3963354b54483b18db92abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542d3b18db32abc710])) (.tip ([0x355a3963954bd4463b20db32ab4710])))
    (.tip ([0x355a3963954b54463abcdb32b20710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463ab4daf2acc710])) (.tip ([0x355a3964854b54463accdaf2ae4710]))) (.fork (.tip
    ([0x355a3964854e54463accdad2abc710])) (.tip ([0x355a3964854b54393b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3963954b542f3accdc62b20710])) (.tip ([0x355a3962f54e54463accdc82ab4710])))
    (.fork (.tip ([0x355a39639552142f3b18db32ab4710])) (.tip
    ([0x355a3962f54b54333b18dc82ae4710]))))) (.fork (.fork (.fork (.tip
    ([0x355a3964854b54393accdaf2b18710])) (.tip ([0x355a3963954b54483b18db32abc710]))) (.fork (.tip
    ([0x355a3963955214463accdaf2ab4710])) (.tip ([0x355a3963954b54333b18daf2b20710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a39639552142d3b18db32abc710])))
    (.tip ([0x355a3963955194483ab4db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54333b18dad2abc710])) (.tip ([0x355a3963954b542f3accdc62b20710]))) (.fork (.tip
    ([0x355a3962d54e54483b18daf2acc710])) (.tip ([0x355a3963954bd4483b18db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3963354e54463b20dad2abc710])) (.tip ([0x355a3964854e54463ab4db32abc710])))
    (.tip ([0x355a3964654e54483ab4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963354e54463b20daf2ab4710])) (.tip ([0x355a3963954b542f3b18db32b20710]))) (.fork (.tip
    ([0x355a3964654e54483accdaf2ab4710])) (.tip ([0x355a3964654b54483accdb92abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463accdad2abc710])) (.tip ([0x355a3963954b54483b18db32abc710])))
    (.tip ([0x355a39639552142d3abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963955214463accdad2abc710])) (.tip ([0x355a3964654b54483accdaf2ae4710]))) (.fork (.tip
    ([0x355a3962d54e54463accdc82abc710])) (.tip ([0x355a3964854b54333b18db92abc710])))) (.fork
    (.fork (.tip ([0x355a3964854e542f3accdc62ab4710])) (.tip ([0x355a3963954b54463b20db32abc710])))
    (.tip ([0x355a3964854b54463accdaf2ae4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e54333b18daf2ab4710])) (.tip ([0x355a3964854b54393b18daf2acc710]))) (.fork (.tip
    ([0x355a3963954cd4463b20dad2abc710])) (.tip ([0x355a3962f54b54483b18db32ae4710])))) (.fork
    (.fork (.tip ([0x355a3963955194483abcdb32ab4710])) (.tip ([0x355a3962d54e54463b20db32abc710])))
    (.tip ([0x355a3964854b54393b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463abcdb32ab4710])) (.tip ([0x355a3964854e542d3accdc62abc710]))) (.fork (.tip
    ([0x355a3964854cd4463ae4daf2ab4710])) (.tip ([0x355a3962f54e54483b18db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3962f54e54463accdc82ab4710])) (.tip ([0x355a3963954b54483accdc62abc710])))
    (.tip ([0x355a3964654b54483accdb92abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963955214463abcdb32ab4710])) (.tip ([0x355a3964854e54463abcdb32ab4710]))) (.fork (.tip
    ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854b54393accdc62abc710])) (.tip ([0x355a3963954bd4483b18db32ab4710])))
    (.tip ([0x355a3962d54e54483accdaf2b18710])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x355a3964854e542d3abcdb32b18710])) (.tip ([0x355a3963954b54483abcdb32b18710])))
    (.fork (.tip ([0x355a3963955214463accdad2abc710])) (.tip ([0x355a3962f54e54463accdc82ab4710]))))
    (.fork (.fork (.tip ([0x355a3962f54b54483b18db32ae4710])) (.tip
    ([0x355a3964854bd4463accdb92ab4710]))) (.fork (.tip ([0x355a3964654b54483accdaf2ae4710])) (.tip
    ([0x355a3962d54e54333b18dc82abc710]))))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e542d3accdaf2b18710])) (.tip ([0x355a3964854e542d3b18db32abc710]))) (.fork (.tip
    ([0x355a3963955194483accdaf2ab4710])) (.tip ([0x355a3963954b54333b18daf2b20710])))) (.fork
    (.fork (.tip ([0x355a3964654e54483ab4db32abc710])) (.tip ([0x355a3964854b54393b18db32abc710])))
    (.tip ([0x355a3962d54e54483accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e54463accdad2abc710])) (.tip ([0x355a3962d54e542f3b18db32b20710]))) (.fork (.tip
    ([0x355a3964854b54393b18daf2acc710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3962f54e54483accdc62ab4710])) (.tip ([0x355a3962d54e54483b18db32abc710])))
    (.tip ([0x355a3964654cd4483ae4dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854b54463accdaf2ae4710])) (.tip ([0x355a3963954b54483b18daf2acc710]))) (.fork (.tip
    ([0x355a3964654e54483abcdb32ab4710])) (.tip ([0x355a3962d54e54483accdc62abc710])))) (.fork
    (.fork (.tip ([0x355a39639552142d3accdc62abc710])) (.tip ([0x355a3964854bd4393b18db32ab4710])))
    (.tip ([0x355a3964854b54393abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964855194393accdad2abc710])) (.tip ([0x355a3962d54e54463accdaf2b20710]))) (.fork (.tip
    ([0x355a3962d54e54483accdc62abc710])) (.tip ([0x355a3964854b54333b18db92abc710])))) (.fork
    (.fork (.tip ([0x355a3962f54b54483accdc62ae4710])) (.tip ([0x355a3962f54b54463accdc82ae4710])))
    (.tip ([0x355a3964854e54463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3962d54e542f3accdc62b20710])) (.tip ([0x355a3962d54e54463abcdb32b20710]))) (.fork (.tip
    ([0x355a3963954cd4483b18dad2abc710])) (.tip ([0x355a3964854e54333b18daf2ab4710])))) (.fork
    (.fork (.tip ([0x355a3963354e54483b18daf2ab4710])) (.tip ([0x355a3964854b54463ae4db32abc710])))
    (.tip ([0x355a3963954b54463accdaf2b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a39639552142d3accdaf2b18710])) (.tip ([0x355a3963954b54483accdaf2b18710]))) (.fork (.tip
    ([0x355a3963954cd4483b18daf2ab4710])) (.tip ([0x355a3963954bd4483b18db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3962f54b54463accdc82ae4710])) (.tip ([0x355a3964854b54463accdb92abc710])))
    (.tip ([0x355a3964654e54483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854b54463abcdb32ae4710])) (.tip ([0x355a3963955214463abcdb32ab4710]))) (.fork (.tip
    ([0x355a3964854e54463abcdb32ab4710])) (.tip ([0x355a3963954cd4483b18dad2abc710])))) (.fork
    (.fork (.tip ([0x355a3963955214463ab4db32abc710])) (.tip ([0x355a3964854bd4393b18db32ab4710])))
    (.tip ([0x355a3963954b54483accdaf2b18710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964654e54483ab4daf2acc710])) (.tip ([0x355a3964854e54463accdaf2ab4710]))) (.fork (.tip
    ([0x355a3962d54e54463accdc82abc710])) (.tip ([0x355a3964854b54393b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3962d54e542f3accdc62b20710])) (.tip ([0x355a3963954bd4463accdc82ab4710])))
    (.fork (.tip ([0x355a3963954b542f3b18db32b20710])) (.tip
    ([0x355a3963954bd4333b18dc82ab4710]))))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e542d3accdaf2b18710])) (.tip ([0x355a3963954b54483b18db32abc710]))) (.fork (.tip
    ([0x355a3963954cd4483b18daf2ab4710])) (.tip ([0x355a3963354b54483b18daf2ae4710])))) (.fork
    (.fork (.tip ([0x355a3964854b54333b18daf2ae4710])) (.tip ([0x355a3963954b54483b18db32abc710])))
    (.tip ([0x355a3964854b54393accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3963354e54483b18dad2abc710])) (.tip ([0x355a3962d54e542f3accdc62b20710]))) (.fork (.tip
    ([0x355a3964854e54463ab4daf2acc710])) (.tip ([0x355a3963954bd4483accdc62ab4710])))) (.fork
    (.fork (.tip ([0x355a3964854e54463accdaf2ab4710])) (.tip ([0x355a3963954b54463b20db32abc710])))
    (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3964854e542f3b18db32ab4710])) (.tip ([0x355a3963954cd4463b20daf2ab4710]))) (.fork (.tip
    ([0x355a3963354e54483b18daf2ab4710])) (.tip ([0x355a3963954b54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854b54463accdb92abc710])) (.tip ([0x355a3962f54b54483b18db32ae4710])))
    (.tip ([0x355a3962d54e54483abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964654e54483accdaf2ab4710])) (.tip ([0x355a3964854b542f3b18db32ae4710]))) (.fork (.tip
    ([0x355a3962d54e54483accdc62abc710])) (.tip ([0x355a3962d54e54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3964854b542f3accdc62ae4710])) (.tip ([0x355a3962d54e54463b20db32abc710])))
    (.tip ([0x355a3964854e54463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x355a3963354e54483b18daf2ab4710])) (.tip ([0x355a39639552142d3b18daf2acc710]))) (.fork (.tip
    ([0x355a3964854b54463ae4db32abc710])) (.tip ([0x355a3963954bd4483b18db32ab4710])))) (.fork
    (.fork (.tip ([0x355a3963955214463abcdb32ab4710])) (.tip ([0x355a3963954b54463accdc82abc710])))
    (.tip ([0x355a3964854e542d3b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x355a3964854e542d3accdaf2b18710])) (.tip ([0x355a39639552142d3accdc62abc710]))) (.fork (.tip
    ([0x355a3963954b54463b20daf2acc710])) (.tip ([0x355a3964854b54333b18daf2ae4710])))) (.fork
    (.fork (.tip ([0x355a3963955194483ab4db32abc710])) (.tip ([0x355a3962d54e54483accdc62abc710])))
    (.tip ([0x355a3964654e54483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x355a3962f54b54463b20db32ae4710])) (.tip ([0x355a3964854bd4463ae4db32ab4710]))) (.fork (.tip
    ([0x355a3962d54e54463accdaf2b20710])) (.tip ([0x355a3962d54e54483b18db32abc710])))) (.fork
    (.fork (.tip ([0x355a3963954b54483accdc62abc710])) (.tip ([0x355a3964854bd4393accdc62ab4710])))
    (.tip ([0x355a3963954b542f3b18db32b20710])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564855194393ab4daf2acc710])) (.tip
    ([0xe5ad562d54e542f3b18db32b20710]))) (.fork (.tip ([0xe5ad562d54e54483accdc62abc710])) (.tip
    ([0xe5ad563954bd4483accdc62ab4710])))) (.fork (.fork (.tip ([0xe5ad564854e542f3b18db32ab4710]))
    (.tip ([0xe5ad563954bd4463b20db32ab4710]))) (.fork (.tip ([0xe5ad564654e54483accdaf2ab4710]))
    (.tip ([0xe5ad562d54e54483b18db32abc710]))))) (.fork (.fork (.fork (.tip
    ([0xe5ad563954b54483accdaf2b18710])) (.tip ([0xe5ad563954b54483accdc62abc710]))) (.fork (.tip
    ([0xe5ad564854e54463abcdb32ab4710])) (.tip ([0xe5ad564854e54333b18daf2ab4710])))) (.fork (.fork
    (.tip ([0xe5ad564854b54393b18db32abc710])) (.tip ([0xe5ad563954b54483accdc62abc710]))) (.tip
    ([0xe5ad563954b54483accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564654b54483accdaf2ae4710])) (.tip ([0xe5ad564854e542f3b18db32ab4710]))) (.fork (.tip
    ([0xe5ad562d54e54483accdc62abc710])) (.tip ([0xe5ad564854b54333b18db92abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854e542f3accdc62ab4710])) (.tip ([0xe5ad563354bd4463b20db92ab4710]))) (.tip
    ([0xe5ad564854e542f3accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad563354b54483b18daf2ae4710])) (.tip ([0xe5ad563954b54483b18daf2acc710]))) (.fork (.tip
    ([0xe5ad564654b54483ae4daf2acc710])) (.tip ([0xe5ad564654b54483ae4db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854e542d3b18db32abc710])) (.tip ([0xe5ad562d54e54463accdc82abc710]))) (.tip
    ([0xe5ad564854b54333b18daf2ae4710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564855194393accdaf2ab4710])) (.tip ([0xe5ad563955214463accdaf2ab4710]))) (.fork (.tip
    ([0xe5ad562d54e54483b18db32abc710])) (.tip ([0xe5ad562d54e54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad562f54e54483accdc62ab4710])) (.tip ([0xe5ad562f54e54463b20db32ab4710]))) (.tip
    ([0xe5ad563954b542f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad562d54e54483accdaf2b18710])) (.tip ([0xe5ad563954b54483abcdb32b18710]))) (.fork (.tip
    ([0xe5ad564854b542f3b18db32ae4710])) (.tip ([0xe5ad563354e54483b18daf2ab4710])))) (.fork (.fork
    (.tip ([0xe5ad563955214333b18daf2ab4710])) (.tip ([0xe5ad562d54e54483b18db32abc710]))) (.tip
    ([0xe5ad563954b54483accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564854e542d3b18daf2acc710])) (.tip ([0xe5ad562f54b54483accdc62ae4710]))) (.fork (.tip
    ([0xe5ad563954b54463b20daf2acc710])) (.tip ([0xe5ad564854bd4333b18db92ab4710])))) (.fork (.fork
    (.tip ([0xe5ad564854e54463accdaf2ab4710])) (.tip ([0xe5ad562d54e54463b20db32abc710]))) (.tip
    ([0xe5ad564654e54483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad5639552142f3b18db32ab4710])) (.tip ([0xe5ad564854e54463accdaf2ab4710]))) (.fork (.tip
    ([0xe5ad564654e54483abcdb32ab4710])) (.tip ([0xe5ad563354b54483b18db92abc710])))) (.fork (.fork
    (.tip ([0xe5ad562d54e54463accdc82abc710])) (.tip ([0xe5ad564854bd4463ae4db32ab4710]))) (.tip
    ([0xe5ad564854b54463abcdb32ae4710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564854b54393abcdb32b18710])) (.tip ([0xe5ad562d54e54483abcdb32b18710]))) (.fork (.tip
    ([0xe5ad564854b54463accdb92abc710])) (.tip ([0xe5ad564654b54483ae4db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854b542f3accdc62ae4710])) (.tip ([0xe5ad563954bd4463accdc82ab4710]))) (.fork
    (.tip ([0xe5ad564654e54483accdaf2ab4710])) (.tip ([0xe5ad563954b54333b18dc82abc710]))))) (.fork
    (.fork (.fork (.tip ([0xe5ad5639552142d3accdaf2b18710])) (.tip
    ([0xe5ad5639552142d3b18db32abc710]))) (.fork (.tip ([0xe5ad564854e54463accdaf2ab4710])) (.tip
    ([0xe5ad562d54e54333b18daf2b20710])))) (.fork (.fork (.tip ([0xe5ad564654e54483accdaf2ab4710]))
    (.tip ([0xe5ad564854e542d3b18db32abc710]))) (.tip ([0xe5ad564654e54483ab4db32abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564654e54483accdad2abc710])) (.tip
    ([0xe5ad562d54e542f3b18db32b20710]))) (.fork (.tip ([0xe5ad563954b54483b18daf2acc710])) (.tip
    ([0xe5ad564654bd4483ae4db32ab4710])))) (.fork (.fork (.tip ([0xe5ad564854e54463accdad2abc710]))
    (.tip ([0xe5ad564854b54463ae4db32abc710]))) (.tip ([0xe5ad563954cd4483b18dad2abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad563954b54463accdaf2b20710])) (.tip
    ([0xe5ad562d54e542f3b18db32b20710]))) (.fork (.tip ([0xe5ad564654b54483abcdb32ae4710])) (.tip
    ([0xe5ad562d54e54483accdc62abc710])))) (.fork (.fork (.tip ([0xe5ad562d54e54483accdc62abc710]))
    (.tip ([0xe5ad563954bd4483b18db32ab4710]))) (.tip ([0xe5ad564854e542d3abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad563955194483accdad2abc710])) (.tip
    ([0xe5ad563954b54463accdaf2b20710]))) (.fork (.tip ([0xe5ad564854e54463accdad2abc710])) (.tip
    ([0xe5ad564854e54333b18dad2abc710])))) (.fork (.fork (.tip ([0xe5ad562f54e54483accdc62ab4710]))
    (.tip ([0xe5ad563354b54463b20db92abc710]))) (.tip ([0xe5ad564654e54483accdaf2ab4710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad562d54e542f3accdc62b20710])) (.tip
    ([0xe5ad564854b54393b18daf2acc710]))) (.fork (.tip ([0xe5ad564854cd4463ae4dad2abc710])) (.tip
    ([0xe5ad563955214333b18daf2ab4710])))) (.fork (.fork (.tip ([0xe5ad564855194393abcdb32ab4710]))
    (.tip ([0xe5ad563954b54463b20db32abc710]))) (.tip ([0xe5ad562d54e54463accdaf2b20710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564854e54463accdaf2ab4710])) (.tip
    ([0xe5ad564854b54393accdc62abc710]))) (.fork (.tip ([0xe5ad562d54e54483b18daf2acc710])) (.tip
    ([0xe5ad563954bd4483b18db32ab4710])))) (.fork (.fork (.tip ([0xe5ad562f54e54463accdc82ab4710]))
    (.tip ([0xe5ad563954b54463accdc82abc710]))) (.tip ([0xe5ad564654e54483accdad2abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad563955214463abcdb32ab4710])) (.tip
    ([0xe5ad563954b54463abcdb32b20710]))) (.fork (.tip ([0xe5ad564854b54463accdaf2ae4710])) (.tip
    ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork (.tip ([0xe5ad563955214463ab4db32abc710]))
    (.tip ([0xe5ad564854e542f3b18db32ab4710]))) (.tip ([0xe5ad562d54e54483accdaf2b18710]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad5639552142d3abcdb32b18710]))
    (.tip ([0xe5ad563954b54483abcdb32b18710]))) (.fork (.tip ([0xe5ad564854e54463accdad2abc710]))
    (.tip ([0xe5ad563954bd4463accdc82ab4710])))) (.fork (.fork (.tip
    ([0xe5ad562f54e54483b18db32ab4710])) (.tip ([0xe5ad563954bd4463b20db32ab4710]))) (.fork (.tip
    ([0xe5ad563955194483accdaf2ab4710])) (.tip ([0xe5ad563954b54333b18dc82abc710]))))) (.fork (.fork
    (.fork (.tip ([0xe5ad563954b542f3accdc62b20710])) (.tip ([0xe5ad564854b54393b18db32abc710])))
    (.fork (.tip ([0xe5ad564855194393accdaf2ab4710])) (.tip ([0xe5ad563954b54333b18daf2b20710]))))
    (.fork (.fork (.tip ([0xe5ad563955214463ab4db32abc710])) (.tip
    ([0xe5ad562d54e54333b18dc82abc710]))) (.tip ([0xe5ad564654e54483accdad2abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564654e54483abcdb32ab4710])) (.tip
    ([0xe5ad563954b542f3b18db32b20710]))) (.fork (.tip ([0xe5ad562f54b54333b18dc82ae4710])) (.tip
    ([0xe5ad563955214333b18dad2abc710])))) (.fork (.fork (.tip ([0xe5ad5639552142f3accdc62ab4710]))
    (.tip ([0xe5ad563954b54483b18db32abc710]))) (.tip ([0xe5ad562f54e54483accdc62ab4710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad563955214463accdaf2ab4710])) (.tip
    ([0xe5ad562d54e54483b18daf2acc710]))) (.fork (.tip ([0xe5ad563954cd4483b18daf2ab4710])) (.tip
    ([0xe5ad563954b54483accdc62abc710])))) (.fork (.fork (.tip ([0xe5ad564854e542d3accdc62abc710]))
    (.tip ([0xe5ad563954b54463accdc82abc710]))) (.tip ([0xe5ad562d54e54333b18daf2b20710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad563955214463accdaf2ab4710])) (.tip
    ([0xe5ad562d54e54463accdaf2b20710]))) (.fork (.tip ([0xe5ad564854e542d3accdc62abc710])) (.tip
    ([0xe5ad564654b54483accdb92abc710])))) (.fork (.fork (.tip ([0xe5ad563954bd4483accdc62ab4710]))
    (.tip ([0xe5ad562f54b54463b20db32ae4710]))) (.tip ([0xe5ad562f54e54483b18db32ab4710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad563954b542f3accdc62b20710])) (.tip
    ([0xe5ad563954b54463abcdb32b20710]))) (.fork (.tip ([0xe5ad564854cd4393b18dad2abc710])) (.tip
    ([0xe5ad564854b54333b18daf2ae4710])))) (.fork (.fork (.tip ([0xe5ad564854b54333b18daf2ae4710]))
    (.tip ([0xe5ad563954b54483b18db32abc710]))) (.tip ([0xe5ad564854b54463accdaf2ae4710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564854e542d3accdaf2b18710])) (.tip
    ([0xe5ad564854b54463ae4daf2acc710]))) (.fork (.tip ([0xe5ad564854cd4393b18daf2ab4710])) (.tip
    ([0xe5ad563354bd4483b18db92ab4710])))) (.fork (.fork (.tip ([0xe5ad563954bd4463b20db32ab4710]))
    (.tip ([0xe5ad563954b54483accdc62abc710]))) (.tip ([0xe5ad563354e54483b18dad2abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad564854e54463abcdb32ab4710])) (.tip
    ([0xe5ad563955214463abcdb32ab4710]))) (.fork (.tip ([0xe5ad563955194483abcdb32ab4710])) (.tip
    ([0xe5ad563354e54483b18dad2abc710])))) (.fork (.fork (.tip ([0xe5ad564854e54463ab4db32abc710]))
    (.tip ([0xe5ad563954b54463b20db32abc710]))) (.tip ([0xe5ad564854b54393accdaf2b18710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad563955214463ab4daf2acc710])) (.tip
    ([0xe5ad564854e54463accdaf2ab4710]))) (.fork (.tip ([0xe5ad563954b54463accdc82abc710])) (.tip
    ([0xe5ad564854e542d3b18db32abc710])))) (.fork (.fork (.tip ([0xe5ad564854e542f3accdc62ab4710]))
    (.tip ([0xe5ad562f54e54463accdc82ab4710]))) (.fork (.tip ([0xe5ad5639552142f3b18db32ab4710]))
    (.tip ([0xe5ad562f54e54333b18dc82ab4710]))))) (.fork (.fork (.fork (.tip
    ([0xe5ad564854e542d3accdaf2b18710])) (.tip ([0xe5ad562d54e54483b18db32abc710]))) (.fork (.tip
    ([0xe5ad564854cd4393b18daf2ab4710])) (.tip ([0xe5ad563354b54483b18daf2ae4710])))) (.fork (.fork
    (.tip ([0xe5ad564854e54333b18daf2ab4710])) (.tip ([0xe5ad5639552142d3b18db32abc710]))) (.tip
    ([0xe5ad563955194483ab4db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad563955214333b18dad2abc710])) (.tip ([0xe5ad562d54e542f3accdc62b20710]))) (.fork (.tip
    ([0xe5ad564854b54463ae4daf2acc710])) (.tip ([0xe5ad564654bd4483accdb92ab4710])))) (.fork (.fork
    (.tip ([0xe5ad563354e54463b20daf2ab4710])) (.tip ([0xe5ad564854b54463ae4db32abc710]))) (.tip
    ([0xe5ad564654b54483ae4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad563354b54463b20daf2ae4710])) (.tip ([0xe5ad564854cd4463ae4daf2ab4710]))) (.fork (.tip
    ([0xe5ad563955194483accdaf2ab4710])) (.tip ([0xe5ad562d54e54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad563955214463accdad2abc710])) (.tip ([0xe5ad562f54e54483b18db32ab4710]))) (.tip
    ([0xe5ad563954b54483abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564854e54463accdaf2ab4710])) (.tip ([0xe5ad564854b54463accdaf2ae4710]))) (.fork (.tip
    ([0xe5ad563954b54483accdc62abc710])) (.tip ([0xe5ad563354b54483b18db92abc710])))) (.fork (.fork
    (.tip ([0xe5ad5639552142f3accdc62ab4710])) (.tip ([0xe5ad563954b54463b20db32abc710]))) (.tip
    ([0xe5ad564854e54463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad563955214333b18daf2ab4710])) (.tip ([0xe5ad564854e542d3b18daf2acc710]))) (.fork (.tip
    ([0xe5ad564854e54463ab4db32abc710])) (.tip ([0xe5ad562f54e54483b18db32ab4710])))) (.fork (.fork
    (.tip ([0xe5ad564854e54463abcdb32ab4710])) (.tip ([0xe5ad564854b54463accdb92abc710]))) (.tip
    ([0xe5ad563954b54483b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad562d54e54463abcdb32b20710])) (.tip ([0xe5ad564854e542d3accdc62abc710]))) (.fork (.tip
    ([0xe5ad563954cd4463b20daf2ab4710])) (.tip ([0xe5ad562f54b54483b18db32ae4710])))) (.fork (.fork
    (.tip ([0xe5ad564855194393ab4db32abc710])) (.tip ([0xe5ad562d54e54483accdc62abc710]))) (.tip
    ([0xe5ad563955194483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad562f54e54463b20db32ab4710])) (.tip ([0xe5ad564854b54463abcdb32ae4710]))) (.fork (.tip
    ([0xe5ad563954b54463accdaf2b20710])) (.tip ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854e542d3accdc62abc710])) (.tip ([0xe5ad563954b54483b18db32abc710]))) (.tip
    ([0xe5ad563954b54483accdaf2b18710]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe5ad563955194483ab4daf2acc710])) (.tip ([0xe5ad564654b54483abcdb32ae4710])))
    (.fork (.tip ([0xe5ad564854e54463accdad2abc710])) (.tip ([0xe5ad564854bd4463accdb92ab4710]))))
    (.fork (.fork (.tip ([0xe5ad564854b542f3b18db32ae4710])) (.tip
    ([0xe5ad562f54e54463b20db32ab4710]))) (.fork (.tip ([0xe5ad564654e54483accdaf2ab4710])) (.tip
    ([0xe5ad563954b54333b18dc82abc710]))))) (.fork (.fork (.fork (.tip
    ([0xe5ad562d54e54483accdaf2b18710])) (.tip ([0xe5ad563954b54463accdc82abc710]))) (.fork (.tip
    ([0xe5ad564854b54463abcdb32ae4710])) (.tip ([0xe5ad563955214333b18daf2ab4710])))) (.fork (.fork
    (.tip ([0xe5ad564854e54463ab4db32abc710])) (.tip ([0xe5ad563954b54333b18dc82abc710]))) (.tip
    ([0xe5ad562d54e54483accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564854e54333b18daf2ab4710])) (.tip ([0xe5ad5639552142f3b18db32ab4710]))) (.fork (.tip
    ([0xe5ad562f54e54333b18dc82ab4710])) (.tip ([0xe5ad564854e54333b18dad2abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854e542f3accdc62ab4710])) (.tip ([0xe5ad564854b54393b18db32abc710]))) (.tip
    ([0xe5ad562d54e542f3accdc62b20710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad564854e54463accdaf2ab4710])) (.tip ([0xe5ad563954b54483b18daf2acc710]))) (.fork (.tip
    ([0xe5ad564654cd4483ae4daf2ab4710])) (.tip ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad5639552142d3b18db32abc710])) (.tip ([0xe5ad562d54e54463accdc82abc710]))) (.tip
    ([0xe5ad563954b54333b18daf2b20710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad563955194483accdaf2ab4710])) (.tip ([0xe5ad563954b54463accdaf2b20710]))) (.fork (.tip
    ([0xe5ad563954b54483accdc62abc710])) (.tip ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad562f54e54483accdc62ab4710])) (.tip ([0xe5ad563954b54463b20db32abc710]))) (.tip
    ([0xe5ad564854e542f3b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad562d54e54463accdaf2b20710])) (.tip ([0xe5ad563954b54463abcdb32b20710]))) (.fork (.tip
    ([0xe5ad563954b542f3b18db32b20710])) (.tip ([0xe5ad563954cd4483b18daf2ab4710])))) (.fork (.fork
    (.tip ([0xe5ad564854e54333b18daf2ab4710])) (.tip ([0xe5ad563954b54483b18db32abc710]))) (.tip
    ([0xe5ad562d54e54483accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad5639552142d3b18daf2acc710])) (.tip ([0xe5ad563954b54483b18daf2acc710]))) (.fork (.tip
    ([0xe5ad562d54e54463b20daf2acc710])) (.tip ([0xe5ad563954bd4333b18dc82ab4710])))) (.fork (.fork
    (.tip ([0xe5ad563955214463accdaf2ab4710])) (.tip ([0xe5ad564854b54393accdc62abc710]))) (.tip
    ([0xe5ad563955194483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad564854b542f3b18db32ae4710])) (.tip ([0xe5ad563955214463accdaf2ab4710]))) (.fork (.tip
    ([0xe5ad563955194483abcdb32ab4710])) (.tip ([0xe5ad563354b54483b18db92abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854e542d3b18db32abc710])) (.tip ([0xe5ad563954bd4463b20db32ab4710]))) (.tip
    ([0xe5ad563954b54463abcdb32b20710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564854e54463ab4daf2acc710])) (.tip ([0xe5ad564854b54463accdaf2ae4710]))) (.fork (.tip
    ([0xe5ad564854e54463accdad2abc710])) (.tip ([0xe5ad564854b54393b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad563954b542f3accdc62b20710])) (.tip ([0xe5ad562f54e54463accdc82ab4710]))) (.fork
    (.tip ([0xe5ad5639552142f3b18db32ab4710])) (.tip ([0xe5ad562f54b54333b18dc82ae4710]))))) (.fork
    (.fork (.fork (.tip ([0xe5ad564854b54393accdaf2b18710])) (.tip
    ([0xe5ad563954b54483b18db32abc710]))) (.fork (.tip ([0xe5ad563955214463accdaf2ab4710])) (.tip
    ([0xe5ad563954b54333b18daf2b20710])))) (.fork (.fork (.tip ([0xe5ad564854e54463accdaf2ab4710]))
    (.tip ([0xe5ad5639552142d3b18db32abc710]))) (.tip ([0xe5ad563955194483ab4db32abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564854e54333b18dad2abc710])) (.tip
    ([0xe5ad563954b542f3accdc62b20710]))) (.fork (.tip ([0xe5ad562d54e54483b18daf2acc710])) (.tip
    ([0xe5ad563954bd4483b18db32ab4710])))) (.fork (.fork (.tip ([0xe5ad563354e54463b20dad2abc710]))
    (.tip ([0xe5ad564854e54463ab4db32abc710]))) (.tip ([0xe5ad564654e54483ab4db32abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad563354e54463b20daf2ab4710])) (.tip
    ([0xe5ad563954b542f3b18db32b20710]))) (.fork (.tip ([0xe5ad564654e54483accdaf2ab4710])) (.tip
    ([0xe5ad564654b54483accdb92abc710])))) (.fork (.fork (.tip ([0xe5ad564854e54463accdad2abc710]))
    (.tip ([0xe5ad563954b54483b18db32abc710]))) (.tip ([0xe5ad5639552142d3abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad563955214463accdad2abc710])) (.tip
    ([0xe5ad564654b54483accdaf2ae4710]))) (.fork (.tip ([0xe5ad562d54e54463accdc82abc710])) (.tip
    ([0xe5ad564854b54333b18db92abc710])))) (.fork (.fork (.tip ([0xe5ad564854e542f3accdc62ab4710]))
    (.tip ([0xe5ad563954b54463b20db32abc710]))) (.tip ([0xe5ad564854b54463accdaf2ae4710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad564854e54333b18daf2ab4710])) (.tip
    ([0xe5ad564854b54393b18daf2acc710]))) (.fork (.tip ([0xe5ad563954cd4463b20dad2abc710])) (.tip
    ([0xe5ad562f54b54483b18db32ae4710])))) (.fork (.fork (.tip ([0xe5ad563955194483abcdb32ab4710]))
    (.tip ([0xe5ad562d54e54463b20db32abc710]))) (.tip ([0xe5ad564854b54393b18daf2acc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564854e54463abcdb32ab4710])) (.tip
    ([0xe5ad564854e542d3accdc62abc710]))) (.fork (.tip ([0xe5ad564854cd4463ae4daf2ab4710])) (.tip
    ([0xe5ad562f54e54483b18db32ab4710])))) (.fork (.fork (.tip ([0xe5ad562f54e54463accdc82ab4710]))
    (.tip ([0xe5ad563954b54483accdc62abc710]))) (.tip ([0xe5ad564654b54483accdb92abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad563955214463abcdb32ab4710])) (.tip
    ([0xe5ad564854e54463abcdb32ab4710]))) (.fork (.tip ([0xe5ad564854e54463accdaf2ab4710])) (.tip
    ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork (.tip ([0xe5ad564854b54393accdc62abc710]))
    (.tip ([0xe5ad563954bd4483b18db32ab4710]))) (.tip ([0xe5ad562d54e54483accdaf2b18710]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad564854e542d3abcdb32b18710]))
    (.tip ([0xe5ad563954b54483abcdb32b18710]))) (.fork (.tip ([0xe5ad563955214463accdad2abc710]))
    (.tip ([0xe5ad562f54e54463accdc82ab4710])))) (.fork (.fork (.tip
    ([0xe5ad562f54b54483b18db32ae4710])) (.tip ([0xe5ad564854bd4463accdb92ab4710]))) (.fork (.tip
    ([0xe5ad564654b54483accdaf2ae4710])) (.tip ([0xe5ad562d54e54333b18dc82abc710]))))) (.fork (.fork
    (.fork (.tip ([0xe5ad564854e542d3accdaf2b18710])) (.tip ([0xe5ad564854e542d3b18db32abc710])))
    (.fork (.tip ([0xe5ad563955194483accdaf2ab4710])) (.tip ([0xe5ad563954b54333b18daf2b20710]))))
    (.fork (.fork (.tip ([0xe5ad564654e54483ab4db32abc710])) (.tip
    ([0xe5ad564854b54393b18db32abc710]))) (.tip ([0xe5ad562d54e54483accdc62abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad564854e54463accdad2abc710])) (.tip
    ([0xe5ad562d54e542f3b18db32b20710]))) (.fork (.tip ([0xe5ad564854b54393b18daf2acc710])) (.tip
    ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork (.tip ([0xe5ad562f54e54483accdc62ab4710]))
    (.tip ([0xe5ad562d54e54483b18db32abc710]))) (.tip ([0xe5ad564654cd4483ae4dad2abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad564854b54463accdaf2ae4710])) (.tip
    ([0xe5ad563954b54483b18daf2acc710]))) (.fork (.tip ([0xe5ad564654e54483abcdb32ab4710])) (.tip
    ([0xe5ad562d54e54483accdc62abc710])))) (.fork (.fork (.tip ([0xe5ad5639552142d3accdc62abc710]))
    (.tip ([0xe5ad564854bd4393b18db32ab4710]))) (.tip ([0xe5ad564854b54393abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad564855194393accdad2abc710])) (.tip
    ([0xe5ad562d54e54463accdaf2b20710]))) (.fork (.tip ([0xe5ad562d54e54483accdc62abc710])) (.tip
    ([0xe5ad564854b54333b18db92abc710])))) (.fork (.fork (.tip ([0xe5ad562f54b54483accdc62ae4710]))
    (.tip ([0xe5ad562f54b54463accdc82ae4710]))) (.tip ([0xe5ad564854e54463accdaf2ab4710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad562d54e542f3accdc62b20710])) (.tip
    ([0xe5ad562d54e54463abcdb32b20710]))) (.fork (.tip ([0xe5ad563954cd4483b18dad2abc710])) (.tip
    ([0xe5ad564854e54333b18daf2ab4710])))) (.fork (.fork (.tip ([0xe5ad563354e54483b18daf2ab4710]))
    (.tip ([0xe5ad564854b54463ae4db32abc710]))) (.tip ([0xe5ad563954b54463accdaf2b20710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xe5ad5639552142d3accdaf2b18710])) (.tip
    ([0xe5ad563954b54483accdaf2b18710]))) (.fork (.tip ([0xe5ad563954cd4483b18daf2ab4710])) (.tip
    ([0xe5ad563954bd4483b18db32ab4710])))) (.fork (.fork (.tip ([0xe5ad562f54b54463accdc82ae4710]))
    (.tip ([0xe5ad564854b54463accdb92abc710]))) (.tip ([0xe5ad564654e54483accdad2abc710])))) (.fork
    (.fork (.fork (.tip ([0xe5ad564854b54463abcdb32ae4710])) (.tip
    ([0xe5ad563955214463abcdb32ab4710]))) (.fork (.tip ([0xe5ad564854e54463abcdb32ab4710])) (.tip
    ([0xe5ad563954cd4483b18dad2abc710])))) (.fork (.fork (.tip ([0xe5ad563955214463ab4db32abc710]))
    (.tip ([0xe5ad564854bd4393b18db32ab4710]))) (.tip ([0xe5ad563954b54483accdaf2b18710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xe5ad564654e54483ab4daf2acc710])) (.tip
    ([0xe5ad564854e54463accdaf2ab4710]))) (.fork (.tip ([0xe5ad562d54e54463accdc82abc710])) (.tip
    ([0xe5ad564854b54393b18db32abc710])))) (.fork (.fork (.tip ([0xe5ad562d54e542f3accdc62b20710]))
    (.tip ([0xe5ad563954bd4463accdc82ab4710]))) (.fork (.tip ([0xe5ad563954b542f3b18db32b20710]))
    (.tip ([0xe5ad563954bd4333b18dc82ab4710]))))) (.fork (.fork (.fork (.tip
    ([0xe5ad564854e542d3accdaf2b18710])) (.tip ([0xe5ad563954b54483b18db32abc710]))) (.fork (.tip
    ([0xe5ad563954cd4483b18daf2ab4710])) (.tip ([0xe5ad563354b54483b18daf2ae4710])))) (.fork (.fork
    (.tip ([0xe5ad564854b54333b18daf2ae4710])) (.tip ([0xe5ad563954b54483b18db32abc710]))) (.tip
    ([0xe5ad564854b54393accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad563354e54483b18dad2abc710])) (.tip ([0xe5ad562d54e542f3accdc62b20710]))) (.fork (.tip
    ([0xe5ad564854e54463ab4daf2acc710])) (.tip ([0xe5ad563954bd4483accdc62ab4710])))) (.fork (.fork
    (.tip ([0xe5ad564854e54463accdaf2ab4710])) (.tip ([0xe5ad563954b54463b20db32abc710]))) (.tip
    ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad564854e542f3b18db32ab4710])) (.tip ([0xe5ad563954cd4463b20daf2ab4710]))) (.fork (.tip
    ([0xe5ad563354e54483b18daf2ab4710])) (.tip ([0xe5ad563954b54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854b54463accdb92abc710])) (.tip ([0xe5ad562f54b54483b18db32ae4710]))) (.tip
    ([0xe5ad562d54e54483abcdb32b18710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564654e54483accdaf2ab4710])) (.tip ([0xe5ad564854b542f3b18db32ae4710]))) (.fork (.tip
    ([0xe5ad562d54e54483accdc62abc710])) (.tip ([0xe5ad562d54e54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad564854b542f3accdc62ae4710])) (.tip ([0xe5ad562d54e54463b20db32abc710]))) (.tip
    ([0xe5ad564854e54463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad563354e54483b18daf2ab4710])) (.tip ([0xe5ad5639552142d3b18daf2acc710]))) (.fork (.tip
    ([0xe5ad564854b54463ae4db32abc710])) (.tip ([0xe5ad563954bd4483b18db32ab4710])))) (.fork (.fork
    (.tip ([0xe5ad563955214463abcdb32ab4710])) (.tip ([0xe5ad563954b54463accdc82abc710]))) (.tip
    ([0xe5ad564854e542d3b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xe5ad564854e542d3accdaf2b18710])) (.tip ([0xe5ad5639552142d3accdc62abc710]))) (.fork (.tip
    ([0xe5ad563954b54463b20daf2acc710])) (.tip ([0xe5ad564854b54333b18daf2ae4710])))) (.fork (.fork
    (.tip ([0xe5ad563955194483ab4db32abc710])) (.tip ([0xe5ad562d54e54483accdc62abc710]))) (.tip
    ([0xe5ad564654e54483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0xe5ad562f54b54463b20db32ae4710])) (.tip ([0xe5ad564854bd4463ae4db32ab4710]))) (.fork (.tip
    ([0xe5ad562d54e54463accdaf2b20710])) (.tip ([0xe5ad562d54e54483b18db32abc710])))) (.fork (.fork
    (.tip ([0xe5ad563954b54483accdc62abc710])) (.tip ([0xe5ad564854bd4393accdc62ab4710]))) (.tip
    ([0xe5ad563954b542f3b18db32b20710]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x33592154650e4eb536bca8c])) (.tip ([0x2f58cd5395120ec636d4a8c]))) (.tip
    ([0x3559215395118eb336bca8c]))) (.fork (.tip ([0x2f592153950d4ec636cca8c])) (.tip
    ([0x3558bd5395118ec836cca8c])))) (.fork (.fork (.tip ([0x3959215355118eaf36cca8c])) (.tip
    ([0x2f592153950d4eb33718a8c]))) (.fork (.tip ([0x3959195355120eaf36cca8c])) (.tip
    ([0x2f59195355120eb936cca8c]))))) (.fork (.fork (.fork (.tip ([0x46592153950d4eb336bca8c]))
    (.tip ([0x4658d55395120eaf36cca8c]))) (.fork (.tip ([0x3558bd53950ccec63720a8c])) (.tip
    ([0x2f58e55355120ec636cca8c])))) (.fork (.fork (.tip ([0x3558bd5395118eb33720a8c])) (.tip
    ([0x4858e553550bcec636cca8c]))) (.fork (.tip ([0x2f58e55335120ec636d4a8c])) (.tip
    ([0x4858e553550ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3559195395120eb336bca8c])) (.tip ([0x3958bd53550ccec63720a8c]))) (.tip
    ([0x4658d55395120eaf36cca8c]))) (.fork (.tip ([0x2f59215395118eb336d4a8c])) (.tip
    ([0x2f58e55355120eb33718a8c])))) (.fork (.fork (.tip ([0x3958bd5355120eb33718a8c])) (.tip
    ([0x3558e55485118eaf36cca8c]))) (.fork (.tip ([0x3558e554850bcec636cca8c])) (.tip
    ([0x2f592153950ccec636d4a8c]))))) (.fork (.fork (.fork (.tip ([0x4858d553950bceb33718a8c]))
    (.tip ([0x35592153950bcec636cca8c]))) (.fork (.tip ([0x3959215355118eaf36cca8c])) (.tip
    ([0x3558e552f5120ec636cca8c])))) (.fork (.fork (.tip ([0x3558cd5395120ec636bca8c])) (.tip
    ([0x3558bd5395118ec836cca8c]))) (.fork (.tip ([0x2f58e55355120eb33718a8c])) (.tip
    ([0x3558bd5395120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3359195395120eb536bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))) (.tip
    ([0x33592153950d4ec636bca8c]))) (.fork (.tip ([0x3558e552f5120eb33718a8c])) (.tip
    ([0x2f59215355118eb936cca8c])))) (.fork (.fork (.tip ([0x3958bd5355120ec636cca8c])) (.tip
    ([0x2f58e554850d4ec636cca8c]))) (.fork (.tip ([0x4858e55355118eb336bca8c])) (.tip
    ([0x35591952f5120eb336e4a8c]))))) (.fork (.fork (.fork (.tip ([0x35592154650e4eb336bca8c]))
    (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip ([0x3358d55395118ec836bca8c])) (.tip
    ([0x3558e552f5118eb33720a8c])))) (.fork (.fork (.tip ([0x2f58e55485118eb536cca8c])) (.tip
    ([0x3558e55485118eb336bca8c]))) (.fork (.tip ([0x2f58cd5395120ec636d4a8c])) (.tip
    ([0x3558e55335120ec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2f58cd5395120ec636d4a8c])) (.tip ([0x3558e55465120eb336bca8c]))) (.fork (.tip
    ([0x2f59215395118eb336d4a8c])) (.tip ([0x2f58d553950ccec63720a8c])))) (.fork (.fork (.tip
    ([0x3558bd5395120eb33718a8c])) (.tip ([0x3358e554850d4ec636bca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558e552f5120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3959215355118eb336bca8c])) (.tip ([0x4858d553950bceb33718a8c]))) (.fork (.tip
    ([0x2f58e55335118ec836d4a8c])) (.tip ([0x35592153950bcec636cca8c])))) (.fork (.fork (.tip
    ([0x2f58e554850d4eb33718a8c])) (.tip ([0x3958bd5355118ec836cca8c]))) (.fork (.tip
    ([0x2f58e55465120eb536cca8c])) (.tip ([0x2f59195355120eb336e4a8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x46592153550e4eaf36cca8c])) (.tip
    ([0x2f58e55355120ec636cca8c]))) (.tip ([0x33592153550e4ec636bca8c]))) (.fork (.tip
    ([0x2f592153550e4eb33718a8c])) (.tip ([0x2f58e55355120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3958bd5355118ec836cca8c])) (.tip ([0x2f58e55355118eb33720a8c]))) (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x2f592153550e4ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x4858e553550bceb33718a8c])) (.tip ([0x3558e55485118eb336bca8c]))) (.fork (.tip
    ([0x3358d55395120ec636bca8c])) (.tip ([0x2f58e55355118ec836cca8c])))) (.fork (.fork (.tip
    ([0x2f58e55465120eb536cca8c])) (.tip ([0x3558e55335118ec836bca8c]))) (.fork (.tip
    ([0x35591952f5120eb936cca8c])) (.tip ([0x3958cd5355120ec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f59215395118eb336d4a8c])) (.tip ([0x4658e55355120eb336bca8c]))) (.fork (.tip
    ([0x2f58d55395120ec636cca8c])) (.tip ([0x2f58e55355120eb33718a8c])))) (.fork (.fork (.tip
    ([0x39592153550bceb33718a8c])) (.tip ([0x33592153550e4ec636bca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x35591952f5120eb936cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558cd5395120ec636bca8c])) (.tip ([0x4858d553950bcec636cca8c]))) (.fork (.tip
    ([0x4858e553550bcec636cca8c])) (.tip ([0x35592152f5118eb936cca8c])))) (.fork (.fork (.tip
    ([0x3558e55485118eaf36cca8c])) (.tip ([0x3558e552f5118eb33720a8c]))) (.fork (.tip
    ([0x2f58d55395120eb33718a8c])) (.tip ([0x2f58e55355120ec636cca8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f592154650e4eb336d4a8c])) (.tip ([0x2f58d553950ccec63720a8c])))
    (.tip ([0x46592153550e4eaf36cca8c]))) (.fork (.tip ([0x2f59215395118eb336d4a8c])) (.tip
    ([0x2f592153550e4eb33718a8c])))) (.fork (.fork (.tip ([0x3558e554850bceb33718a8c])) (.tip
    ([0x2f58e55355120ec636cca8c]))) (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x2f58cd5355120ec636e4a8c]))))) (.fork (.fork (.fork (.tip ([0x4858d55395118eb336bca8c]))
    (.tip ([0x3959215355118eb336bca8c]))) (.fork (.tip ([0x3559215335118eb936bca8c])) (.tip
    ([0x3558bd5395118eb33720a8c])))) (.fork (.fork (.tip ([0x39592153550ccec636bca8c])) (.tip
    ([0x3559215395118eaf36cca8c]))) (.fork (.tip ([0x2f59195355120eb336e4a8c])) (.tip
    ([0x35592153950ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4658e554850d4eb336bca8c])) (.tip ([0x3559195395120eaf36cca8c]))) (.fork (.tip
    ([0x3558e552f5120eb33718a8c])) (.tip ([0x2f58e554850d4ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558cd5395118ec836bca8c])) (.tip ([0x3358d55395120ec636bca8c]))) (.fork (.tip
    ([0x4858d553950bceb33718a8c])) (.tip ([0x35592153950ccec636bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x35592153950bcec636cca8c])) (.tip ([0x4658e55355120eb336bca8c]))) (.fork (.tip
    ([0x3359195355120eb936bca8c])) (.tip ([0x3558e552f5120eb33718a8c])))) (.fork (.fork (.tip
    ([0x2f58e55485118eb336d4a8c])) (.tip ([0x3558e552f5118ec836cca8c]))) (.fork (.tip
    ([0x3558e55465120eb336bca8c])) (.tip ([0x3558e552f5120ec636cca8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x4658e554850d4eaf36cca8c])) (.tip
    ([0x2f58e55355120ec636cca8c]))) (.tip ([0x3558e55485118eb336bca8c]))) (.fork (.tip
    ([0x2f58e55485118eb536cca8c])) (.tip ([0x3558cd52f5118ec836e4a8c])))) (.fork (.fork (.tip
    ([0x3558e55485118eaf36cca8c])) (.tip ([0x2f58e55355120eb33718a8c]))) (.fork (.tip
    ([0x3558e55465120eaf36cca8c])) (.tip ([0x35592152f50e4ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e55465120eb336bca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x33592153550e4ec636bca8c])) (.tip ([0x2f58e55355120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558bd5395118eb33720a8c])) (.tip ([0x3559215335118eb936bca8c]))) (.fork (.tip
    ([0x3559195395120eaf36cca8c])) (.tip ([0x4858d553950ccec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x35592153950ccec636bca8c])) (.tip ([0x3558bd53950ccec63720a8c]))) (.tip
    ([0x4858e55355118eaf36cca8c]))) (.fork (.tip ([0x3558e552f5118eb33720a8c])) (.tip
    ([0x2f58d55395120eb33718a8c])))) (.fork (.fork (.tip ([0x35592153950bceb33718a8c])) (.tip
    ([0x3558e55485118eaf36cca8c]))) (.fork (.tip ([0x4858e553550bcec636cca8c])) (.tip
    ([0x2f58e55355120ec636cca8c]))))) (.fork (.fork (.fork (.tip ([0x35592153950ccec636bca8c]))
    (.tip ([0x4858e553550bcec636cca8c]))) (.fork (.tip ([0x39592153550bcec636cca8c])) (.tip
    ([0x3558bd5395120ec636cca8c])))) (.fork (.fork (.tip ([0x3558e55465120eaf36cca8c])) (.tip
    ([0x3558e552f5118ec836cca8c]))) (.fork (.tip ([0x2f58d55395120eb33718a8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3558e55465120eb336bca8c])) (.tip ([0x2f58e553550ccec63720a8c]))) (.tip
    ([0x4858e553550ccec636bca8c]))) (.fork (.tip ([0x3558bd5395120eb33718a8c])) (.tip
    ([0x2f58e55355118ec836cca8c])))) (.fork (.fork (.tip ([0x35592153950bceb33718a8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))) (.fork (.tip ([0x4858d55395118eb336bca8c])) (.tip
    ([0x2f592153950ccec636d4a8c]))))) (.fork (.fork (.fork (.tip ([0x46592153950d4eb336bca8c]))
    (.tip ([0x3558e55485118eb336bca8c]))) (.fork (.tip ([0x3558e55335120ec636bca8c])) (.tip
    ([0x3558bd5395118eb33720a8c])))) (.fork (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x3558e55485118eaf36cca8c]))) (.fork (.tip ([0x2f59195395120eb336d4a8c])) (.tip
    ([0x35592153950ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3358e554850d4ec636bca8c])) (.tip ([0x4858d553950bcec636cca8c]))) (.fork (.tip
    ([0x3558bd5395118eb33720a8c])) (.tip ([0x2f592153950d4ec636cca8c])))) (.fork (.fork (.tip
    ([0x2f58cd5395118ec836d4a8c])) (.tip ([0x3358e55355120ec636bca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3958bd5355120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558cd5395118ec836bca8c])) (.tip ([0x3358e55355120ec636bca8c]))) (.fork (.tip
    ([0x2f59215355118eb936cca8c])) (.tip ([0x2f58e55355120ec636cca8c])))) (.fork (.fork (.tip
    ([0x2f59215395118eb336d4a8c])) (.tip ([0x2f58cd5355118ec836e4a8c]))) (.fork (.tip
    ([0x35592154650e4eb336bca8c])) (.tip ([0x3558bd5395120ec636cca8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3359215395118eb536bca8c])) (.tip
    ([0x2f58d55395120ec636cca8c]))) (.tip ([0x3358e55355120ec636bca8c]))) (.fork (.tip
    ([0x2f592153950d4eb33718a8c])) (.tip ([0x2f59215355118eb936cca8c])))) (.fork (.fork (.tip
    ([0x39592153550bcec636cca8c])) (.tip ([0x35592152f50e4ec636cca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x2f58e55355120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x4658e554850d4eb336bca8c])) (.tip ([0x4858d55395118eb336bca8c]))) (.fork (.tip
    ([0x3359215395118eb536bca8c])) (.tip ([0x2f59215355118eb336e4a8c])))) (.fork (.fork (.tip
    ([0x35592152f50e4ec636cca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x2f59195395120eb336d4a8c])) (.tip ([0x3558cd5395120ec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f592153950ccec636d4a8c])) (.tip ([0x4658d55395120eb336bca8c]))) (.fork (.tip
    ([0x2f592153950d4eb33718a8c])) (.tip ([0x2f58e553550ccec63720a8c])))) (.fork (.fork (.tip
    ([0x35592153950bceb33718a8c])) (.tip ([0x35592153350e4ec636bca8c]))) (.fork (.tip
    ([0x3959215355118eb336bca8c])) (.tip ([0x35592152f50ccec636e4a8c]))))) (.fork (.fork (.fork
    (.tip ([0x3559215395118eb336bca8c])) (.tip ([0x4858e553550bceb33718a8c]))) (.fork (.tip
    ([0x2f58e55335120ec636d4a8c])) (.tip ([0x2f58e55355118ec836cca8c])))) (.fork (.fork (.tip
    ([0x2f58e554850d4ec636cca8c])) (.tip ([0x3558e552f5118eb33720a8c]))) (.fork (.tip
    ([0x2f59195395120eb536cca8c])) (.tip ([0x2f58d55395120eb33718a8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f58e55485118eb336d4a8c])) (.tip ([0x2f58e553550ccec63720a8c])))
    (.tip ([0x4658e554850d4eaf36cca8c]))) (.fork (.tip ([0x2f59215355118eb336e4a8c])) (.tip
    ([0x2f59215355118eb336e4a8c])))) (.fork (.fork (.tip ([0x4858d553950bceb33718a8c])) (.tip
    ([0x3558e55465120eaf36cca8c]))) (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x2f592153550ccec636e4a8c]))))) (.fork (.fork (.fork (.tip ([0x3558e554850bceb33718a8c]))
    (.tip ([0x39592153550bcec636cca8c]))) (.fork (.tip ([0x3358e55355118ec836bca8c])) (.tip
    ([0x3558e552f5118eb33720a8c])))) (.fork (.fork (.tip ([0x35592153950ccec636bca8c])) (.tip
    ([0x35592152f5118eb936cca8c]))) (.fork (.tip ([0x2f58e55465120eb336d4a8c])) (.tip
    ([0x3558e554850ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x3558e55465120eaf36cca8c]))) (.fork (.tip
    ([0x2f58d55395120eb33718a8c])) (.tip ([0x2f58d55395120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558e55485118eb336bca8c])) (.tip ([0x4858d553950bcec636cca8c]))) (.fork (.tip
    ([0x3558bd5395120eb33718a8c])) (.tip ([0x3558e554850ccec636bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x39592153550bcec636cca8c])) (.tip ([0x2f592153550e4eb33718a8c]))) (.fork (.tip
    ([0x3558e55335120ec636bca8c])) (.tip ([0x3558e552f5118eb33720a8c])))) (.fork (.fork (.tip
    ([0x35592152f5118eb336e4a8c])) (.tip ([0x3558e552f5118ec836cca8c]))) (.fork (.tip
    ([0x3559195395120eb336bca8c])) (.tip ([0x2f58cd5355120ec636e4a8c])))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3358e55465120eb536bca8c])) (.tip
    ([0x2f58e55335120ec636d4a8c]))) (.tip ([0x4858e55355118eb336bca8c]))) (.fork (.tip
    ([0x2f59215395118eb536cca8c])) (.tip ([0x3558cd52f5118ec836e4a8c])))) (.fork (.fork (.tip
    ([0x3558e55485118eaf36cca8c])) (.tip ([0x2f58e554850d4eb33718a8c]))) (.fork (.tip
    ([0x3558cd5395120ec636bca8c])) (.tip ([0x2f592153550e4ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x4658e55355120eb336bca8c])) (.tip ([0x3959215355118eb336bca8c]))) (.fork (.tip
    ([0x3958bd53550ccec63720a8c])) (.tip ([0x3558e552f5120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558bd5395118eb33720a8c])) (.tip ([0x3558e554850bcec636cca8c]))) (.fork (.tip
    ([0x2f59195395120eb536cca8c])) (.tip ([0x3558e554850ccec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3959195355120eb336bca8c])) (.tip ([0x3558bd53950ccec63720a8c]))) (.tip
    ([0x3959215355118eaf36cca8c]))) (.fork (.tip ([0x2f58e55355118eb33720a8c])) (.tip
    ([0x2f58d55395120eb33718a8c])))) (.fork (.fork (.tip ([0x3558bd5395120eb33718a8c])) (.tip
    ([0x4858e55355118eaf36cca8c]))) (.fork (.tip ([0x4858e553550bcec636cca8c])) (.tip
    ([0x2f58e554850ccec636d4a8c]))))) (.fork (.fork (.fork (.tip ([0x35592153950bceb33718a8c]))
    (.tip ([0x3558e554850bcec636cca8c]))) (.fork (.tip ([0x3559215395118eaf36cca8c])) (.tip
    ([0x2f58e55355120ec636cca8c])))) (.fork (.fork (.tip ([0x35592154650e4eaf36cca8c])) (.tip
    ([0x3558bd5395118ec836cca8c]))) (.fork (.tip ([0x3558e552f5120eb33718a8c])) (.tip
    ([0x3558bd5395120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x35592154650e4eb336bca8c])) (.tip ([0x2f58e553550ccec63720a8c]))) (.tip
    ([0x39592153550ccec636bca8c]))) (.fork (.tip ([0x2f58d55395120eb33718a8c])) (.tip
    ([0x35592152f5118eb936cca8c])))) (.fork (.fork (.tip ([0x39592153550bceb33718a8c])) (.tip
    ([0x2f58e55355120ec636cca8c]))) (.fork (.tip ([0x3558e55485118eb336bca8c])) (.tip
    ([0x2f592153550ccec636e4a8c]))))) (.fork (.fork (.fork (.tip ([0x46592153950d4eb336bca8c]))
    (.tip ([0x4858e55355118eb336bca8c]))) (.fork (.tip ([0x35592153350e4ec636bca8c])) (.tip
    ([0x2f58d55395118eb33720a8c])))) (.fork (.fork (.tip ([0x2f59195395120eb536cca8c])) (.tip
    ([0x3558e55485118eb336bca8c]))) (.fork (.tip ([0x2f59195395120eb336d4a8c])) (.tip
    ([0x39592153550ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33592153950d4ec636bca8c])) (.tip ([0x4858e553550bcec636cca8c]))) (.fork (.tip
    ([0x2f58d55395118eb33720a8c])) (.tip ([0x2f592153550e4ec636cca8c])))) (.fork (.fork (.tip
    ([0x2f59215395118eb336d4a8c])) (.tip ([0x3358e55355120ec636bca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x4858e55355118eb336bca8c])) (.tip ([0x3958bd5355120eb33718a8c]))) (.fork (.tip
    ([0x2f59215395118eb536cca8c])) (.tip ([0x3558e552f5120ec636cca8c])))) (.fork (.fork (.tip
    ([0x2f58d55395120eb33718a8c])) (.tip ([0x3958bd5355118eb33720a8c]))) (.fork (.tip
    ([0x46592153550e4eb336bca8c])) (.tip ([0x2f58d55395120ec636cca8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x35592154650e4eaf36cca8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))) (.tip ([0x35592153350e4ec636bca8c]))) (.fork (.tip
    ([0x35592152f50e4eb33718a8c])) (.tip ([0x2f58d55395120ec636cca8c])))) (.fork (.fork (.tip
    ([0x35592153950bcec636cca8c])) (.tip ([0x2f592153550e4ec636cca8c]))) (.fork (.tip
    ([0x3959215355118eb336bca8c])) (.tip ([0x2f58d55395120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x46592153950d4eb336bca8c])) (.tip ([0x4858e55355118eb336bca8c]))) (.fork (.tip
    ([0x3359215355118eb936bca8c])) (.tip ([0x2f58d55395118ec836cca8c])))) (.fork (.fork (.tip
    ([0x2f592153550e4ec636cca8c])) (.tip ([0x3558e55335118ec836bca8c]))) (.fork (.tip
    ([0x2f58e55355120ec636cca8c])) (.tip ([0x3958cd5355120ec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f59195395120eb336d4a8c])) (.tip ([0x4658d55395120eb336bca8c]))) (.fork (.tip
    ([0x2f58e55355120eb33718a8c])) (.tip ([0x3558e552f5120eb33718a8c])))) (.fork (.fork (.tip
    ([0x35592153950bceb33718a8c])) (.tip ([0x33592153550e4ec636bca8c]))) (.fork (.tip
    ([0x3559195395120eb336bca8c])) (.tip ([0x3558e552f5120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3958cd5355120ec636bca8c])) (.tip ([0x4858d553950bcec636cca8c]))) (.fork (.tip
    ([0x2f592153350e4ec636d4a8c])) (.tip ([0x3558e552f5118ec836cca8c])))) (.fork (.fork (.tip
    ([0x2f592153950d4ec636cca8c])) (.tip ([0x3558bd5395118eb33720a8c]))) (.fork (.tip
    ([0x3558bd5395120eb33718a8c])) (.tip ([0x2f58e55355120eb33718a8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f58e55465120eb336d4a8c])) (.tip ([0x3558bd53950ccec63720a8c])))
    (.tip ([0x46592153950d4eaf36cca8c]))) (.fork (.tip ([0x2f58e55485118eb336d4a8c])) (.tip
    ([0x2f58e55355120eb33718a8c])))) (.fork (.fork (.tip ([0x35592153950bceb33718a8c])) (.tip
    ([0x4658e55355120eaf36cca8c]))) (.fork (.tip ([0x3959195355120eb336bca8c])) (.tip
    ([0x2f58d55395120ec636cca8c]))))) (.fork (.fork (.fork (.tip ([0x4858e553550bceb33718a8c]))
    (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip ([0x3558e55335118ec836bca8c])) (.tip
    ([0x2f58e55355118eb33720a8c])))) (.fork (.fork (.tip ([0x3558e554850ccec636bca8c])) (.tip
    ([0x3959215355118eaf36cca8c]))) (.fork (.tip ([0x35591952f5120eb336e4a8c])) (.tip
    ([0x3558e554850ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x4658e55355120eaf36cca8c]))) (.fork (.tip
    ([0x2f58d55395120eb33718a8c])) (.tip ([0x2f58e55355120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3358e55355120ec636bca8c]))) (.fork (.tip
    ([0x35592153950bceb33718a8c])) (.tip ([0x35592153950ccec636bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e554850bcec636cca8c])) (.tip ([0x3558e55465120eb336bca8c]))) (.fork (.tip
    ([0x3559195335120eb936bca8c])) (.tip ([0x35592152f5118eb336e4a8c])))) (.fork (.fork (.tip
    ([0x2f59215355118eb336e4a8c])) (.tip ([0x2f58e55355118ec836cca8c]))) (.fork (.tip
    ([0x4658d55395120eb336bca8c])) (.tip ([0x2f58cd5355120ec636e4a8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x46592153950d4eaf36cca8c])) (.tip
    ([0x2f58e55355120ec636cca8c]))) (.tip ([0x4858d55395118eb336bca8c]))) (.fork (.tip
    ([0x2f58e55485118eb536cca8c])) (.tip ([0x2f592153550e4ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558bd5395118ec836cca8c])) (.tip ([0x3558e552f5120eb33718a8c]))) (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x2f592153950d4ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x4658d55395120eb336bca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x3358e55355120ec636bca8c])) (.tip ([0x2f59215355118eb936cca8c])))) (.fork (.fork (.tip
    ([0x2f592154650e4eb536cca8c])) (.tip ([0x3559215335118eb936bca8c]))) (.fork (.tip
    ([0x2f59195355120eb936cca8c])) (.tip ([0x4858e553550ccec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3559195395120eaf36cca8c])) (.tip ([0x3558e552f50ccec63720a8c]))) (.tip
    ([0x46592153550e4eb336bca8c]))) (.fork (.tip ([0x2f58d55395118eb33720a8c])) (.tip
    ([0x3558bd5395120eb33718a8c])))) (.fork (.fork (.tip ([0x3558e554850bceb33718a8c])) (.tip
    ([0x4858d55395118eaf36cca8c]))) (.fork (.tip ([0x35592153950bcec636cca8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))))) (.fork (.fork (.fork (.tip ([0x3558e554850ccec636bca8c]))
    (.tip ([0x3558e554850bcec636cca8c]))) (.fork (.tip ([0x35592153950bcec636cca8c])) (.tip
    ([0x3958bd5355120ec636cca8c])))) (.fork (.fork (.tip ([0x3559215395118eaf36cca8c])) (.tip
    ([0x35592152f5118eb336e4a8c]))) (.fork (.tip ([0x2f59195395120eb336d4a8c])) (.tip
    ([0x2f59195355120eb936cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3558e55485118eb336bca8c])) (.tip ([0x3558e552f50ccec63720a8c]))) (.tip
    ([0x4858d553950ccec636bca8c]))) (.fork (.tip ([0x2f59215395118eb336d4a8c])) (.tip
    ([0x2f58d55395118ec836cca8c])))) (.fork (.fork (.tip ([0x4858e553550bceb33718a8c])) (.tip
    ([0x2f58d55395120ec636cca8c]))) (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x2f592153550ccec636e4a8c]))))) (.fork (.fork (.fork (.tip ([0x4658d55395120eb336bca8c]))
    (.tip ([0x3959195355120eb336bca8c]))) (.fork (.tip ([0x3358d55395120ec636bca8c])) (.tip
    ([0x2f58d55395118eb33720a8c])))) (.fork (.fork (.tip ([0x35592153950ccec636bca8c])) (.tip
    ([0x4858e55355118eaf36cca8c]))) (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x35592153950ccec636bca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x46592153950d4eb336bca8c])) (.tip ([0x3959195355120eaf36cca8c]))) (.fork (.tip
    ([0x2f58e55355120eb33718a8c])) (.tip ([0x2f58e554850d4ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558cd5395118ec836bca8c])) (.tip ([0x3558e55335120ec636bca8c]))) (.fork (.tip
    ([0x35592153950bceb33718a8c])) (.tip ([0x39592153550ccec636bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3958cd5355118ec836bca8c])) (.tip ([0x3359215355118eb936bca8c]))) (.fork (.tip
    ([0x35592152f5118eb936cca8c])) (.tip ([0x35592152f50e4eb33718a8c])))) (.fork (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x2f58e55355118ec836cca8c]))) (.fork (.tip
    ([0x4658e55355120eb336bca8c])) (.tip ([0x2f58e55355120ec636cca8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3358e55485118eb536bca8c])) (.tip
    ([0x2f58d55395120ec636cca8c]))) (.tip ([0x3558e55335120ec636bca8c]))) (.fork (.tip
    ([0x2f58e55355120eb33718a8c])) (.tip ([0x2f59215395118eb536cca8c])))) (.fork (.fork (.tip
    ([0x3558bd5395120ec636cca8c])) (.tip ([0x2f592153950d4ec636cca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x2f59195355120eb336e4a8c]))))) (.fork (.fork (.fork
    (.tip ([0x46592153550e4eb336bca8c])) (.tip ([0x4858d55395118eb336bca8c]))) (.fork (.tip
    ([0x3358e55355118ec836bca8c])) (.tip ([0x2f58e55355118eb33720a8c])))) (.fork (.fork (.tip
    ([0x2f59215395118eb536cca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x2f58e55465120eb336d4a8c])) (.tip ([0x3558cd5395120ec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2f58e554850ccec636d4a8c])) (.tip ([0x4658e55355120eb336bca8c]))) (.fork (.tip
    ([0x2f58d55395120eb33718a8c])) (.tip ([0x3558e552f50ccec63720a8c])))) (.fork (.fork (.tip
    ([0x3558e554850bceb33718a8c])) (.tip ([0x33592153950d4ec636bca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558cd52f5120ec636e4a8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e55485118eb336bca8c])) (.tip ([0x4858d553950bceb33718a8c]))) (.fork (.tip
    ([0x2f59215335118eb936d4a8c])) (.tip ([0x3558e552f5118ec836cca8c])))) (.fork (.fork (.tip
    ([0x2f592153950d4eb33718a8c])) (.tip ([0x2f58e55355118ec836cca8c]))) (.fork (.tip
    ([0x2f58e55465120eb536cca8c])) (.tip ([0x2f58d55395120eb33718a8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3559215395118eb336bca8c])) (.tip ([0x3558e552f50ccec63720a8c])))
    (.tip ([0x4658e55355120eaf36cca8c]))) (.fork (.tip ([0x35592152f5118eb336e4a8c])) (.tip
    ([0x2f58e55355118eb33720a8c])))) (.fork (.fork (.tip ([0x3558bd5395120eb33718a8c])) (.tip
    ([0x4858e55355118eaf36cca8c]))) (.fork (.tip ([0x3558e554850bcec636cca8c])) (.tip
    ([0x35592152f50ccec636e4a8c]))))) (.fork (.fork (.fork (.tip ([0x4858d553950bceb33718a8c]))
    (.tip ([0x35592153950bcec636cca8c]))) (.fork (.tip ([0x3559215395118eaf36cca8c])) (.tip
    ([0x35592152f50e4ec636cca8c])))) (.fork (.fork (.tip ([0x39592153550ccec636bca8c])) (.tip
    ([0x3558e552f5118ec836cca8c]))) (.fork (.tip ([0x2f59195395120eb336d4a8c])) (.tip
    ([0x3958bd5355120ec636cca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4858d55395118eaf36cca8c])) (.tip ([0x4658e55355120eaf36cca8c]))) (.fork (.tip
    ([0x3558bd5395120eb33718a8c])) (.tip ([0x3558bd5395120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3958bd5355118eb33720a8c])) (.tip ([0x35592153950bcec636cca8c]))) (.fork (.tip
    ([0x2f59195335120eb936d4a8c])) (.tip ([0x4858e553550ccec636bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3559215395118eaf36cca8c])) (.tip ([0x2f592153950d4eb33718a8c]))) (.fork (.tip
    ([0x3559195395120eaf36cca8c])) (.tip ([0x3558bd5395118eb33720a8c])))) (.fork (.fork (.tip
    ([0x2f58d55395118eb33720a8c])) (.tip ([0x2f58d55395118ec836cca8c]))) (.fork (.tip
    ([0x3959215355118eb336bca8c])) (.tip ([0x3558cd52f5120ec636e4a8c]))))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x35592154650e4eb336bca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.tip
    ([0x3558e55485118eb336bca8c]))) (.fork (.tip ([0x3558bd5395118ec836cca8c])) (.tip
    ([0x3559215395118eaf36cca8c])))) (.fork (.fork (.tip ([0x3558e55335118ec836bca8c])) (.tip
    ([0x3558e55485118eaf36cca8c]))) (.fork (.tip ([0x3558e55485118eaf36cca8c])) (.tip
    ([0x35592153950bceb33718a8c]))))) (.fork (.fork (.fork (.tip ([0x3558e554850ccec636bca8c]))
    (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x3559215395118eaf36cca8c])))) (.fork (.fork (.tip ([0x35592153950ccec636bca8c])) (.tip
    ([0x3558e552f5120eb33718a8c]))) (.fork (.tip ([0x3558bd5395120eb33718a8c])) (.tip
    ([0x3558e552f5118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x35592154650e4eb336bca8c])) (.tip ([0x3558e55465120eaf36cca8c]))) (.fork (.tip
    ([0x35592153350e4ec636bca8c])) (.tip ([0x3558bd5395118ec836cca8c])))) (.fork (.fork (.tip
    ([0x35592152f50e4eb33718a8c])) (.tip ([0x3558cd52f5120ec636e4a8c]))) (.fork (.tip
    ([0x3558e552f5120ec636cca8c])) (.tip ([0x35592153950ccec636bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x35592153950ccec636bca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x3559195395120eaf36cca8c])) (.tip ([0x35592152f5118eb336e4a8c])))) (.fork (.fork (.tip
    ([0x35592153950ccec636bca8c])) (.tip ([0x3558bd5395120eb33718a8c]))) (.fork (.tip
    ([0x3559215335118eb936bca8c])) (.tip ([0x3559215395118eb336bca8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3558bd5395118eb33720a8c])) (.tip ([0x3558e552f5120ec636cca8c])))
    (.tip ([0x3559215395118eaf36cca8c]))) (.fork (.tip ([0x35592153950ccec636bca8c])) (.tip
    ([0x3558bd5395120eb33718a8c])))) (.fork (.fork (.tip ([0x3559195395120eaf36cca8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))) (.fork (.tip ([0x35592153950bcec636cca8c])) (.tip
    ([0x3558e552f5118ec836cca8c]))))) (.fork (.fork (.fork (.tip ([0x3558cd5395118ec836bca8c]))
    (.tip ([0x3558cd5395118ec836bca8c]))) (.fork (.tip ([0x35592153950bceb33718a8c])) (.tip
    ([0x3558e552f5120ec636cca8c])))) (.fork (.fork (.tip ([0x3559215395118eaf36cca8c])) (.tip
    ([0x3558cd5395120ec636bca8c]))) (.fork (.tip ([0x3558e55335120ec636bca8c])) (.tip
    ([0x3558bd5395120ec636cca8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x3558e552f5118ec836cca8c]))) (.fork (.tip
    ([0x35592152f5118eb336e4a8c])) (.tip ([0x3559215395118eb336bca8c])))) (.fork (.fork (.tip
    ([0x35592153950ccec636bca8c])) (.tip ([0x3558e552f5120eb33718a8c]))) (.fork (.tip
    ([0x35592153950bcec636cca8c])) (.tip ([0x3558bd53950ccec63720a8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558bd5395120eb33718a8c])) (.tip ([0x3558cd5395120ec636bca8c]))) (.fork (.tip
    ([0x3559195395120eaf36cca8c])) (.tip ([0x35592153950bcec636cca8c])))) (.fork (.fork (.tip
    ([0x3558e55465120eb336bca8c])) (.tip ([0x3558e55465120eaf36cca8c]))) (.fork (.tip
    ([0x3558e554850ccec636bca8c])) (.tip ([0x3558e554850bcec636cca8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x35592154650e4eaf36cca8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))) (.tip ([0x3558e554850bceb33718a8c]))) (.fork (.tip
    ([0x35592152f50e4ec636cca8c])) (.tip ([0x3558cd5395120ec636bca8c])))) (.fork (.fork (.tip
    ([0x35592154650e4eb336bca8c])) (.tip ([0x3558bd5395118eb33720a8c]))) (.fork (.tip
    ([0x35592153950bceb33718a8c])) (.tip ([0x3559195395120eb336bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3559195395120eaf36cca8c])) (.tip ([0x3558e554850ccec636bca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558e554850ccec636bca8c])))) (.fork (.fork (.tip
    ([0x35592154650e4eb336bca8c])) (.tip ([0x3558e55335120ec636bca8c]))) (.fork (.tip
    ([0x3558bd5395118eb33720a8c])) (.tip ([0x35592153950ccec636bca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3558e552f50ccec63720a8c])) (.tip ([0x3559215395118eaf36cca8c]))) (.fork (.tip
    ([0x3558e552f5120ec636cca8c])) (.tip ([0x35592152f50ccec636e4a8c])))) (.fork (.fork (.tip
    ([0x3558e55335120ec636bca8c])) (.tip ([0x3558e552f5120ec636cca8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558e554850bcec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e55335120ec636bca8c])) (.tip ([0x3558bd5395120eb33718a8c]))) (.fork (.tip
    ([0x3558bd5395120ec636cca8c])) (.tip ([0x3558e552f50ccec63720a8c])))) (.fork (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x3558e55485118eb336bca8c]))) (.fork (.tip
    ([0x3558cd52f5118ec836e4a8c])) (.tip ([0x35592153950ccec636bca8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3558e55485118eb336bca8c])) (.tip ([0x3558e55465120eb336bca8c]))) (.fork
    (.tip ([0x35592153950bceb33718a8c])) (.tip ([0x3559195395120eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558e55335120ec636bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))) (.fork (.tip
    ([0x3558e55335120ec636bca8c])) (.tip ([0x3558e552f5118eb33720a8c]))))) (.fork (.fork (.fork
    (.tip ([0x3559195395120eb336bca8c])) (.tip ([0x35592153950bceb33718a8c]))) (.fork (.tip
    ([0x3559215335118eb936bca8c])) (.tip ([0x35592153950ccec636bca8c])))) (.fork (.fork (.tip
    ([0x35591952f5120eb936cca8c])) (.tip ([0x35592153950ccec636bca8c]))) (.fork (.tip
    ([0x3558e55335120ec636bca8c])) (.tip ([0x3558bd5395120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x35592152f50e4eb33718a8c])) (.tip ([0x3558bd5395120ec636cca8c]))) (.fork (.tip
    ([0x35591952f5120eb336e4a8c])) (.tip ([0x3558bd53950ccec63720a8c])))) (.fork (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))) (.fork (.tip
    ([0x3558cd5395118ec836bca8c])) (.tip ([0x3558bd5395120eb33718a8c]))))) (.fork (.fork (.fork
    (.tip ([0x3559195395120eb336bca8c])) (.tip ([0x3558e55485118eb336bca8c]))) (.fork (.tip
    ([0x3558e554850bcec636cca8c])) (.tip ([0x3558e552f5120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558e554850bceb33718a8c])) (.tip ([0x3558bd5395118eb33720a8c]))) (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x3558e552f5120ec636cca8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3558e55465120eb336bca8c])) (.tip
    ([0x3559215395118eb336bca8c]))) (.tip ([0x35592153950bceb33718a8c]))) (.fork (.tip
    ([0x3558bd5395118ec836cca8c])) (.tip ([0x3559195395120eb336bca8c])))) (.fork (.fork (.tip
    ([0x35592153350e4ec636bca8c])) (.tip ([0x35592152f5118eb336e4a8c]))) (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3559215395118eb336bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e55485118eaf36cca8c])) (.tip ([0x3558e554850bcec636cca8c]))) (.fork (.tip
    ([0x35592153950ccec636bca8c])) (.tip ([0x3559215395118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558bd5395118eb33720a8c])) (.tip ([0x3558e55485118eb336bca8c]))) (.fork (.tip
    ([0x3558e55485118eb336bca8c])) (.tip ([0x3558e552f5120eb33718a8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3558e55465120eaf36cca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x3558e55465120eb336bca8c])) (.tip ([0x3558e552f5120eb33718a8c])))) (.fork (.fork (.tip
    ([0x3558e554850ccec636bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))) (.fork (.tip
    ([0x35591952f5120eb336e4a8c])) (.tip ([0x35592153950bcec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e552f5118ec836cca8c])) (.tip ([0x3558e55485118eaf36cca8c]))) (.fork (.tip
    ([0x3558e55485118eaf36cca8c])) (.tip ([0x3558e552f5120ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558e554850ccec636bca8c])) (.tip ([0x35592153950bcec636cca8c]))) (.fork (.tip
    ([0x35592152f5118eb936cca8c])) (.tip ([0x3558bd5395120eb33718a8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x35592153350e4ec636bca8c])) (.tip ([0x3559215395118eb336bca8c])))
    (.tip ([0x3559195395120eb336bca8c]))) (.fork (.tip ([0x35592153950bcec636cca8c])) (.tip
    ([0x3559215395118eaf36cca8c])))) (.fork (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip
    ([0x3558e552f5120ec636cca8c]))) (.fork (.tip ([0x35592153950bcec636cca8c])) (.tip
    ([0x35592153950bcec636cca8c]))))) (.fork (.fork (.fork (.tip ([0x3559195335120eb936bca8c]))
    (.tip ([0x3558e552f5120eb33718a8c]))) (.fork (.tip ([0x3559215395118eb336bca8c])) (.tip
    ([0x35592153950bcec636cca8c])))) (.fork (.fork (.tip ([0x3558e552f5120eb33718a8c])) (.tip
    ([0x3558e552f50ccec63720a8c]))) (.fork (.tip ([0x3558e55335118ec836bca8c])) (.tip
    ([0x35592153950bceb33718a8c])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x35592153950bceb33718a8c])) (.tip ([0x35592152f5118eb936cca8c]))) (.fork (.tip
    ([0x35592152f50ccec636e4a8c])) (.tip ([0x3559215395118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3559215395118eb336bca8c])) (.tip ([0x3558e55335120ec636bca8c]))) (.fork (.tip
    ([0x3558bd5395120eb33718a8c])) (.tip ([0x35592153950bcec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x35592152f50e4ec636cca8c])) (.tip ([0x3558e55335118ec836bca8c]))) (.fork (.tip
    ([0x3558e55485118eb336bca8c])) (.tip ([0x35592152f50e4ec636cca8c])))) (.fork (.fork (.tip
    ([0x3558e55465120eb336bca8c])) (.tip ([0x3558e55485118eaf36cca8c]))) (.fork (.tip
    ([0x3558e554850ccec636bca8c])) (.tip ([0x35592153950bceb33718a8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3559215395118eb336bca8c])) (.tip
    ([0x3558bd5395120eb33718a8c]))) (.tip ([0x3558cd5395120ec636bca8c]))) (.fork (.tip
    ([0x35591952f5120eb936cca8c])) (.tip ([0x3558e55485118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3559195335120eb936bca8c])) (.tip ([0x3559215395118eaf36cca8c]))) (.fork (.tip
    ([0x35592153350e4ec636bca8c])) (.tip ([0x3559195395120eb336bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558e55465120eaf36cca8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x3558e55485118eaf36cca8c])) (.tip ([0x3558cd5395120ec636bca8c])))) (.fork (.fork (.tip
    ([0x3558e55465120eb336bca8c])) (.tip ([0x3558e55465120eaf36cca8c]))) (.fork (.tip
    ([0x3558bd5395120eb33718a8c])) (.tip ([0x3558e55485118eaf36cca8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x35592154650e4eaf36cca8c])) (.tip ([0x3559195395120eaf36cca8c]))) (.fork (.tip
    ([0x35592152f5118eb936cca8c])) (.tip ([0x3559215395118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558e552f5118ec836cca8c])) (.tip ([0x3558e552f5120ec636cca8c]))) (.fork (.tip
    ([0x3558cd5395120ec636bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3559215335118eb936bca8c])) (.tip ([0x35592153950bceb33718a8c]))) (.fork (.tip
    ([0x3558e552f5118ec836cca8c])) (.tip ([0x3559215395118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558e554850bcec636cca8c])) (.tip ([0x3558e554850bcec636cca8c]))) (.fork (.tip
    ([0x3558e552f5118eb33720a8c])) (.tip ([0x3558bd5395120ec636cca8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3559195395120eb336bca8c])) (.tip ([0x3559195395120eaf36cca8c]))) (.fork
    (.tip ([0x3558e55465120eb336bca8c])) (.tip ([0x3558e55485118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558bd5395118ec836cca8c])) (.tip ([0x35592152f50e4ec636cca8c]))) (.fork (.tip
    ([0x3558e554850bcec636cca8c])) (.tip ([0x3558bd5395118eb33720a8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558bd53950ccec63720a8c])) (.tip ([0x3559215395118eb336bca8c]))) (.fork (.tip
    ([0x3559215395118eaf36cca8c])) (.tip ([0x3559195395120eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558cd5395120ec636bca8c])) (.tip ([0x3558bd5395118ec836cca8c]))) (.fork (.tip
    ([0x3559195395120eb336bca8c])) (.tip ([0x3558cd52f5120ec636e4a8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3558e55465120eb336bca8c])) (.tip ([0x3558bd5395120ec636cca8c]))) (.fork (.tip
    ([0x3558e55485118eb336bca8c])) (.tip ([0x3558e554850bcec636cca8c])))) (.fork (.fork (.tip
    ([0x3559195395120eb336bca8c])) (.tip ([0x3558e552f5118ec836cca8c]))) (.fork (.tip
    ([0x3559195395120eb336bca8c])) (.tip ([0x3559215395118eb336bca8c]))))) (.fork (.fork (.fork
    (.tip ([0x3558cd5395120ec636bca8c])) (.tip ([0x3558e55465120eaf36cca8c]))) (.fork (.tip
    ([0x3558e554850bceb33718a8c])) (.tip ([0x3559215395118eb336bca8c])))) (.fork (.fork (.tip
    ([0x3558e552f5118eb33720a8c])) (.tip ([0x3558e55485118eaf36cca8c]))) (.fork (.tip
    ([0x3558e554850bceb33718a8c])) (.tip ([0x3558bd5395118eb33720a8c])))))))))) i)

/-- The stage with 23 crossings scanned. -/
noncomputable def stage23 : Stage :=
  readStage 23 532 1 [14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9,
  31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1,
  7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5,
  17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26,
  14), (24, 28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37,
  29), (34, 38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27)] (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x2081506c101028804102b0a820203180820561b040400901040a83a080800c0208154741010004005])) (.tip
  (readGen [0xb152a3a75428366ca8a] 10 139
  [0x8205515040420601040aa50080840201f81547412c2a08103d801f81546c10103bc004]))) (.tip (readGen
  [0x283ab0d84] 4 132
  [0x4201f8154a0101040803f0274d8202035807e0551d040406a010409d2a08080a401f8158741010080008,
  0x3f02a0a82020de80820541b040416201040ac5008082]))) (.fork (.tip (readGen [0x7542836b0a86] 8
  137 [0xfc0ac3a08081a6020813a6c10102e4041026ca8202043007e0541d0404065010809b585418100a8006,
  0x7e0551d04041cd])) (.tip (readGen [0x283aa8d9b58b0a88] 11 140
  [0x360c082be0210136a8a830206c807c04daa2a0c081b001f8158a811b2a081013201f813654101018000a,
  0x24020813a6c101082003f02b15023a6c10207e404102b1402020bc008405528046ca82040bb007e0551d,
  0x7e04e9b2a0c084])))) (.fork (.fork (.tip (readGen [0x1b50a0e9d58b0a88] 6 134
  [0x58a0101030c0410274d8202023007e0551b040404401040ac3a08d95040802700fc0ac5074181000c009,
  0x7e0542c360c082dc0208158a8101053c04102b0e9b0604145010409b2a080825801f81])) (.tip (readGen
  [0x2c366ce9d50a0a88] 7 136
  [0x82020813a54101023003f02a0e8202042008204d95040408000fc0ac3a08080ac01f81585410100a4008,
  0x4102a8e82020c9007e04d95040414700fc0aa5008082]))) (.fork (.tip (readGen
  [0x6d42854a8e9d58b0a8a] 10 139
  [0x2a8d82020ed007e0551d040416d00fc0ac3608081c601f8158a0101038803f02b140236541020354005, 0x3f]))
  (.tip (readGen [0x2854a8e9d36b0a88] 4 132
  [0xa801f813654101071c03f02a8d82020e300820551d040418801040ac36080823601f815054101037c006,
  0xfc0ac5008083]))))) (.fork (.fork (.fork (.tip (readGen [0x7542858b0d86] 5 133
  [0xfc0ac3a080824401f815474101045560182a00c13605f950304200009404102a940236541020008006,
  0x7e0541d04b0d82040aa808205615040413f])) (.tip (readGen [0x6d52a3a7542858b0a8a] 8 137
  [0x2b0e82020a9807e05528040414d00fc0ac54080817e02081547411b2a081005401f813654101008c006,
  0x2081586c1010734041]))) (.fork (.tip (readGen [0x2c3a7542836a8a88] 8 136
  [0xfc09d360951504080c601040aa3608e9504080bf01040ac500808142020815874d83545410200a8015,
  0x3a5418105c403f02a8e95060413001040aa3a5418104bc03f02a8e9506040d3010409d360951504080c7,
  0x9a01f8158a811d360810356020813a6c10106a80410274d95060419301040aa5008e9b040817400fc09b,
  0x2a0c083c201f8154a011d2a08103b00208154b0a83020e8007e055282a0c0839e01f8158a811d2a08103,
  0x20813aa8a83020f3807e04eaa2a0c083cc0208158a8a83020f1007e0542a])) (.tip (readGen
  [0xa8ea836b0a86] 7 135
  [0x2a081010801f8154a0e8302040007e0562a0404048010409b5854181008404102a8e82586c1020010010,
  0x52404102a961d060412e010409b5854181045c03f02a0d820207b80820542c360c0818402081547411b,
  0x7f403f02a961506041e55405f950304100068803f02b1402020d0807e04e9b040417b5405fa80304100,
  0xfc09d2a080841201f815454101])))) (.fork (.fork (.tip (readGen [0xa0eac36a8a86] 12 141
  [0x404e2a0305401826c0c12a060840004d2c03054017e6c0c12a060840003080820562a3a5420100c0007,
  0x10409d365418107e804102b15023a5410203d0d817c540be04a8a820206d007e055280474a82])) (.tip
  (readGen [0x28367552a58b0a88] 12 142
  [0xfc0ac3a08083f60208158a0101058404102a9402365410200c0003]))) (.fork (.tip (readGen
  [0x2a3ab1428366ca88] 6 134
  [0x4041f400fc09d3609615040816501040aa3a09615040815601040aa5008081d001f81506c101039c005,
  0x7e05415])) (.tip (readGen [0xa962c3aa0d86] 8 137
  [0xc40208158a0101078404102b1402020ef007e0561d040415d00fc09d2a0808264020813a6c1010320008,
  0x4102b0a8202105007e0562a04041e901040aa5008083])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0xa152a3ab0d86] 3 131
  [0x6c02081546c10100d003f02a8e820200e8082056150404015010409b2a080802601f8158a01010044008,
  0x3f02b15020207e807e0541b04040bd01040aa3a08080])) (.tip (readGen [0xb0ea836a8a86] 10 139
  [0x4102b14020210880820562a040420e010409d2a08083b4020813a6c101017c004]))) (.tip (readGen
  [0x6d52a3a7542858b0a8a] 5 133
  [0x58a8101047003f026ca820208a807e0551d046ca8204012807e0561d040401f01040a854741810008008,
  0x3f02b0d82020e2807e0561b040419e01040aa50080823a02081]))) (.fork (.tip (readGen
  [0xa0eac366ca86] 10 139
  [0x820551d04040ef00fc0ac2a08081aea80bf5005f9b02fca817e100013001f815454101024c004])) (.tip
  (readGen [0x2a3ab0d9b50a0a88] 6 134
  [0x58a0101050c03f02b0e820209b007e0561b2a0c0823e01f815054101039c04102a8e825854102009c00b,
  0x2a080834e020813654101068003f02a0e823654102067004102a9402020c8808204dac2a0c082b402081,
  0x7e04d9504041ba010409d])))) (.fork (.fork (.tip (readGen [0xa8e9d58b0d9b50a0a8a] 10 139
  [0x7e0562a04040f001040aa58a0181025c03f0274a820202f808205628040405101040ac547418100b4006,
  0x3f026ca82020ed00])) (.tip (readGen [0x2a50a0e9b58b0a88] 8 136
  [0x820552c500c081600210154a012c3a08d95040c02a00fc0a83a08d95040802201040a854741810014010,
  0x7e055280474d8204098007e05528046ca8204094007e05628046ca8204064007e05528046ca820406300,
  0x8208002a40208158a0e83020a6807e0541d360c0829401f815874d83020a40082056280474d820409900,
  0x10409d3654181077804102a0d82020be2c03054017e740bf3605f84000b52a02fca81]))) (.fork (.tip
  (readGen [0x7552a50a0d9b58b0a8a] 8 137
  [0xb001f813a6c101054803f02b0e82020a400820552804040d300fc0ac5008081a4020813654101015c007,
  0x8204e9504041de01040a83a08083])) (.tip (readGen [0x2c3a75428366ca88] 9 138
  [0xfc0aa3a080840002081585410107ac03f02a9402020e8808204e9b2a0c0812c01f813a6c1010240006,
  0x7e05515040420c]))))) (.fork (.fork (.fork (.tip (readGen [0x2a58b0d9d50a0a88] 13 144
  [0x1040ac3a080813c01f8158a810100c4002])) (.tip (readGen [0x1d50a0d9b58b0a88] 9 138
  [0x58a810104d003f02a940202098807e04d9d2a0c081a802081587411b2a081012c01f8136541010134007,
  0x7e0551d04041f1010409d2a08083d601f81]))) (.fork (.tip (readGen [0x1b50a0e9d58b0a88] 9 138
  [0x2b14023654102035003f02a8e820206000820561b04040ba00fc09d36080816401f8158a010102c4006,
  0x208158a810105ac041])) (.tip (readGen [0x2a3aa0d9b58b0a88] 4 132
  [0x6a0208154a010106c804102b1402020d8807e05628040419d01040a82a080820e01f81507410100f4009,
  0x2081546c101075003f02b1402020e3007e04d9504041bc00fc09d3608083])))) (.fork (.fork (.tip
  (readGen [0x2c54a8e9d50a0d88] 6 134
  [0x7e055283a0c082ac0208158a8d830208b007e0551d040406e00fc09d3608080b601f815454101011c00a,
  0x2b1402020f200820541504041d701040aa2a080833e01f813aa8d83020b38082055280474d82040b280, 0x3f]))
  (.tip (readGen [0x283aa8d9b58b0a88] 8 136
  [0x5001f8136a8a8302063807c04daa2a0c0818c0208158a012a36081016002081587411b545418200a800f,
  0x50a8d83020a900820562a0474d82040a5807e0551d360c08260020815474d8302097807c04daa2a0c082,
  0x7e04e9b04a8a82040f3008204d9504041aa01040aa5008082f8b00c15405f9d02fcd817e10002e201f81,
  0x7e056280474d82040f7807e04e9b04a8a82040f380]))) (.fork (.tip (readGen [0x2a3ab0d9b50a0a88]
  11 140 [0x7e055282a0c081e601f8154a010103c803f02b140202078807e04d9504040e55005f9502fc100026c005,
  0x0])) (.tip (readGen [0xa8e9d50a0d9b58b0a8a] 10 139
  [0x1040aa50080840a021013aa8a83020f600820551b04040e200fc0aa3a08081660208136541010228006,
  0x7e04e95040420d]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2854a8e84] 2 130
  [0x2081506c10102f003f02a8e8202053007e0551b04040a401040ac2a08080d202081586c1010040005])) (.tip
  (readGen [0xa8e9d50a0d9b58b0a8a] 12 141
  [0xc202081547411b2a08101ba02081367551508040da01040aa5008d95040809c00fc09b3a541810184007,
  0x208154a011d2a0810426a00bf3605f82000fd007e0542a3a0c082]))) (.tip (readGen [0x1d50a0d84] 4
  132 [0x20815854101070c03f02a0e82020aa007e0551d04040ab00fc0ac3608080400208158741010048005])))
  (.fork (.tip (readGen [0xa8eac36a0a86] 10 139
  [0x20813654101074c04102a8a8202076808204e95040409200fc0aa50080811401f8150741010130005])) (.tip
  (readGen [0xa0e9d36b0a86] 5 133
  [0x1f813a6c101071004102a8d82020db007e05628040418900fc09b2a08080fa01f81586c1010100005])))) (.fork
  (.fork (.tip (readGen [0x2836a8e9d58b0a88] 8 136
  [0x2058008204e9504040a101080ac5408d95040808701040aa5874181019403e02a8e8236541020124011,
  0x4a8e820409780820562804a8e8204069807e0562a3a0c081a40208158a012a36081017e020813aa8d83,
  0x58a011b2a081032601f8158a011d3608102e20210158a8d83020a6807e0562a04a0e82040a4008205628,
  0x540808404b00c15005f9b0304a818210003de01f8158a012a2a08103cc0208158a811b2a081032802081, 0xfc0ac]))
  (.tip (readGen [0x1d54a942836b0a88] 9 138
  [0x8204e9504041d101040a83a080829801f81587410104c404102a940236541020258004]))) (.fork (.tip
  (readGen [0x283a7552a58b0d88] 9 138
  [0x2a940202065007e0562804040c900fc0ac2a0808122020813a54101012c04102a9402587410200ac008,
  0x41026ca82020b5807e0562a04040d600fc0ac54a0181035003f])) (.tip (readGen [0x2c36a152a3a74a88]
  6 134 [0x46ca82040b7007e0551d04a0a82040b3807e05515040414300fc0a82a080819601f81547410101f8007,
  0x208158a010107e003f02a8d82020eb80820551d]))))) (.fork (.fork (.fork (.tip (readGen
  [0xb0d82] 8 137 [0x4102a0e8202063007e05415040408501040aa3a080804401f8136541010014004])) (.tip
  (readGen [0x283ab0d84] 9 138
  [0x540208158a0101035804102b150202065007e04d9504040b1010409d2a080809a020813a541010128009,
  0x1f813a6c10107ac03f02a8a82020d6008204d95040416c01040aa5008082]))) (.fork (.tip (readGen
  [0x283aa8d84] 4 132
  [0x1f815854101062c03f02b0d8202081807e0552804040ae00fc09d36080815601f8158a810100e8005])) (.tip
  (readGen [0x2c36a0e9d54a8a88] 8 136
  [0x7e0562804a8a8204047007e056280474a820404380820561d04a9415060802a00f809d5054181008800e,
  0xf8b00c15005f9d02fca817e10002e802081506ca83020a9007e056282a0c0819001f8154a0a830206300,
  0x4a0a82040f0808204e9b04a0a82040ef008204e9b04a8a82040e7807e0552804041aa010409b2a08082,
  0x82056280474d8204105008204e9b])))) (.fork (.fork (.tip (readGen [0xa94283ab0a86] 3 131
  [0x2081506c101062804102a9402020c3807e04e9b040407600fc0ac3608080e80208136541010038005])) (.tip
  (readGen [0xa94283ab0d86] 7 135
  [0x40412d00fc0aa58a0181031404102a941b060405c00fc0aa500961d040802900fc0ac5074181008400e,
  0x7ea00c13a06095030420005a403f02a0e9b060415b00fc0ac3a6c1810560041026ca82020a8007e05528,
  0x40f0007e055280474d82040ee8082055280474d82040ee007e0541504041a801040a8545418105cd601,
  0x82056280474d82]))) (.fork (.tip (readGen [0xb152a3a75428366ca8a] 7 135
  [0x4081dc01040aa5009615040815b01040aa3608081d201f815454101025003f0274d8258541020170006,
  0x7e0541504041fd00fc0aa3a09615])) (.tip (readGen [0xa8eac50a0d86] 10 139
  [0x20815854101080403f02a0a82020f900820541d04041ed01040aa506c1810354004])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xb152a3a75428366ca8a] 5 133
  [0x94020815454101067803f02a8d8202073007e0552804040e000fc0ac2a08080e001f813a6c1010168007,
  0x7e0541504041cc01040aa3a08083])) (.tip (readGen [0x2a3ab0d84] 9 138
  [0xd0020815054101065404102a0e8202095007e0561504040ee00fc0aa50080819c01f8150741010324006,
  0xfc0a83608083]))) (.fork (.tip (readGen [0xa0eac366ca86] 11 141
  [0x820551d04040f300fc0ac2a08081b20208154541010264003])) (.tip (readGen
  [0xb0e9d50a0d9b54a8a8a] 7 135
  [0x3a54102048004102b150202050007e04e950404094010409d3609515040808c00fc0aa3a54181020000b,
  0x7e04e9b04041a900fc0aa5008e9504081a200fc09d3654181064803f0274d825854102049c04102b0d82,
  0x1040aa50080841201f8154b0a83020ee80])))) (.fork (.fork (.tip (readGen [0x2c36a8e9d50a0a88]
  6 134 [0xfc0ac50080827201f8158a8a830208b007e0551504040cb00fc0aa3a08080aa01f813654101011c00b,
  0x7e020813654101067c04102b1502020c8807e04eaa2a0c082ce01f8154a0101050c03f02a961d0604140,
  0x10409d2a08083])) (.tip (readGen [0x7552a50a0d86] 8 137
  [0x820561d04041de00fc0a83a08082ba01f815854101052004102a9402586c10200a8004]))) (.fork (.tip
  (readGen [0x283ab0d84] 12 142
  [0x10409d2a08081baa80c1500609b0304a818210001b401f8154541010184003])) (.tip (readGen
  [0x2a3aa0d9b58b0a88] 9 138
  [0xa402081365410106540410274d82020bf00820541b040414e01040a83a080826201f8154741010198009,
  0x208158a0101080c03f02a0a82020f4007e0552804041d900fc0ac5008083]))))) (.fork (.fork (.fork (.tip
  (readGen [0xa0e9d58b0d86] 5 133
  [0xfc09d3608080d801f813654101010004102a8d820201d80820562a040403901040ac50741810094009,
  0x3f02b1402020b300840542c360c082c601f015874d83020aa807e05615040407d])) (.tip (readGen
  [0x2a58b0d9d50a0a88] 9 138
  [0x1f81587410107dc03f026ca820209a807e04d95040413400fc0ac5408080940208154a01010090005]))) (.fork
  (.tip (readGen [0xb14283a7552a366ca8a] 5 133
  [0x2b0a82020b200820551b04b0a82040b1807e04e9b04040e000fc0a83608080f80208154a01010168006,
  0x1f8150541010690041])) (.tip (readGen [0x1d50a0d9b58b0a88] 6 134
  [0x10809b3a54181048c03f02b15020208d00820552804040cf010409d360808186020813654101015400b,
  0x5474101067c04102b0e95060415701040a83a54181055803f02b141d060414500f80ac3a08d950408140,
  0x208158a011d2a08103b601f81])))) (.fork (.fork (.tip (readGen [0xb0d9b3a7552a50a0a8a] 5 133
  [0x54a010104fc0410274a820203e007e0561d040405300f80aa5009615040802500f80ac36541810008007,
  0x7e04d95040419b01040a83a080832001f81])) (.tip (readGen [0xa8d9b50a0e9d58b0a8a] 12 141
  [0x58a011d3608103f401f0158a011b5454182036804102b14023654102026804102b140236541020184005,
  0x208158a811d3608103f602081]))) (.fork (.tip (readGen [0x2a3ab0a84] 9 138
  [0x3f02a0d8202101807e0561b040414e00fc09b2a08081dc01f8154a01010384004])) (.tip (readGen
  [0xb0d9b50a152a3a74a8a] 7 135
  [0x820551b04041fd00fc0aa2a08083ea01f8158a012a3a08102e602081505410103a4004])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x6d42858b0a86] 8 137
  [0x2a8e82020a680820561d04040b001040ac3608080ca02081507411b2a08100540208158a01010014005, 0x41]))
  (.tip (readGen [0xa8ea836b0a86] 10 139
  [0x208154a0101081804102b1402021028082054150404201010409b2a08081e001f81546c101038c005]))) (.tip
  (readGen [0xa0d82] 3 131
  [0x7402081586c101044c03f02b0e8202084807e0541d040410800fc0aa3a080820c01f8158a01010414008,
  0x4102b0a82020e0808204e9b040413b01040aa3a08082]))) (.fork (.tip (readGen [0xb0d9b50a0a86] 8
  137 [0x1c020815474101021c04102a0e8202043008205628040408500fc09b2a08080ca01f8158741010124006,
  0x10409d2a08081])) (.tip (readGen [0xa8ea836b0a86] 3 131
  [0x1a020813a6c101062803f02a9402020c2807e0561b040410f00fc0a82a080816c01f81507410101d8008,
  0x4102a8d82020e000820562804041b0010409b2a08083])))) (.fork (.fork (.tip (readGen
  [0xa8d9b50a0e9d58b0a8a] 7 135
  [0x8a01f8158a012a3608101880208158a012a36081015e01f8158a012a2a08100b8020813a6c101012000d,
  0x58a9403020b7807e0562a360c082a20208158a811d36081029201f815474d8302097007c04daa2a0c081,
  0x3f0274d825454102079404102b1502020bd807e04d95040417900fc0ac5008082e001f81])) (.tip (readGen
  [0xb0d9b50a0e9d54a8a8a] 7 135
  [0x585418104900410275615060411701040aa5054181023003f02a8e950604084010409d58541810084013,
  0x5a403f02b0d95060415100fc09d3654181052403f02a0e95060414101040aa5009615040812701040a8,
  0x26ca82020bd807e0562a040417900fc0ac5009515040817301040ac5008d95040816f00fc0a85854181,
  0x12020813a6c12c2a08103c001f813a6c12a2a081039c0208158a010106a004102a94023a54102064803f,
  0xfc09d3608084]))) (.fork (.tip (readGen [0xa0e9b58b0a86] 8 137
  [0x2081546c10105c403f02a9402020b5007e04e9b040412f00fc09b2a08080ba0208150741010014005])) (.tip
  (readGen [0x2836b0a84] 6 134
  [0x500609b02fca817e100028a02081507411b2a081028001f815874101011804102a0e82586c102000c007,
  0x7e04e9504041cb00fc0aa3a08083740208158a011d3608102dca80c1]))))) (.fork (.fork (.fork (.tip
  (readGen [0x7552a58b0d9b50a0a8a] 10 139
  [0x1040ac3a080812a01f8158a011d2a08100bc01f8158a0101013150182a00bf3605f9502fc20000b4006,
  0x8205528046ca82040af008404d9504040b4])) (.tip (readGen [0xa94283ab0d86] 8 137
  [0x2b140202064007e0552804040c701040ac2a080811a01f813a54101015c03e02a9402587410200a8008,
  0x7e04e9b04041de00fc0ac50080825201f8150741010460041]))) (.fork (.tip (readGen
  [0xa8e9d50a0d86] 3 131
  [0xa0208154a010104e804102a8e8202084007e0561b04040fd00fc09d3608081500208158a810100d0006,
  0xfc0ac2a08083])) (.tip (readGen [0x283a7552a36b0a88] 6 134
  [0x20bd007e0562804a8d82040b700820542c2a0c082ca01f813a6c12c2a08102b401f81506c1010208009,
  0x410274d82020fa007e0562804041b7010409b2a080834e0208154a0101069404102a8a82])))) (.fork (.fork
  (.tip (readGen [0x2a3ab0a84] 2 130
  [0x2081506c101061003f02b0d8202039007e05528040406900fc0a83a08080d00208136541010034005])) (.tip
  (readGen [0x2c50a0e9d54a8d88] 6 134
  [0x7e05528360c082ceb00c154060a80304e817e10002ca01f8158a011d3608102b401f8154a0101016c006,
  0x1f81505410106dc04102a0d82020b400]))) (.fork (.tip (readGen [0xa152a3a74d9b58b0a8a] 12 141
  [0x2601f8150a8d83020fd007e0541d04a8d82040b0807e0551d046d41506080da010409b54541810270005,
  0x2081546c11d2a08104])) (.tip (readGen [0xb152a3aa0d86] 7 135
  [0x546c181031404102a8e82020378082056280474d820402e008205515040404800fc0ac546c181008400e,
  0x57004102b1515060414900fc09d545418104b803f02b151b060411700fc0ac500951b04080cc010409d,
  0x54060a802fce81826c0c108001e500fc0ac500951d04081dd01040aa3a0961504081ce01040aa58a0181,
  0x820561504041fd])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xa0eac366ca86] 3 131
  [0x1f81506c10102dc0410274a820203b807e04e9b040401600fc0aa3a080802a0208154a01010038007,
  0x8205415040418e01040ac2a08082])) (.tip (readGen [0xa8ea858b0d86] 5 133
  [0x2b0a82020a100820562a040412b01040ac3a080824a01f8154a0101045404102a0e8236541020008007,
  0x1040ac2a080832002081586c101056403f]))) (.fork (.tip (readGen [0x2a3a7542836b0a88] 8 136
  [0x6041e600fc0ac5408e9b040817101040aa587418104bc04102a151b06040f800f809b545418103a8007,
  0xfc0aa50080840402081365410107d803f02a9615])) (.tip (readGen [0x2a3ab0d9b50a0a88] 9 138
  [0x54a0e830204b008205528040408901040ac3a08080960208154a012c2a08100560208158741010090009,
  0x20813a5410106b403f02b1402020ca808204d95040414c01040a82a08081dc01f01])))) (.fork (.fork (.tip
  (readGen [0x1d58b0d9b50a0a88] 6 134
  [0x2b15020209b007e04e95040412c00fc0ac5008e95040812300fc0ac5008080aa01f8136541010118009,
  0x1f813674a83020ed8082056280474a82040b38082056283a0c0828002081547410104e4041])) (.tip
  (readGen [0xa0d82] 5 133
  [0xfc0aa3a08082b2b00c15005f9d0304d818210002aa02081587410101b003f02a0e82586c1020094006,
  0x7e0561504041c400fc0ac5008e9b0408163]))) (.fork (.tip (readGen [0x283ab0d84] 10 140
  [0x410274a820206d807e0551d04040d500fc0ac2a08081300208158a810100b0004])) (.tip (readGen
  [0xa152a3a74d9b58b0a8a] 5 133
  [0x2a8d82020ea808204d9504041c800fc0aa3a08083120208154741282a08102c601f81506c1010470006,
  0x208158a010107cc041]))))) (.fork (.fork (.fork (.tip (readGen [0x2c54a8e9d50a0d88] 4 132
  [0x5601f81546c10101a803f0274d820201d008205628040403501040ac2a080803001f8154741010048009,
  0x2081545410106c804102a8d820207f007e0552804040be01040ac5408081])) (.tip (readGen
  [0x75428366d52a58b0a8a] 10 139
  [0x3654102036c04102a94020205a007e0561d046ca820404b807e04d95040404e00fc09b3a5418100b0008,
  0x7e0561d040420601040ac5408e9504081ec540609b0304100057804102b1502]))) (.fork (.tip (readGen
  [0x28367552a58b0a88] 11 140
  [0x40f7280304d818208002c001f815874101039404102a94023654102037003f02b1402365410200b8005,
  0x7e056280474a82])) (.tip (readGen [0x283a74d9b58b0a88] 4 132
  [0x7a02081546c10106d403f02b1402020d1808205628040418801040a82a08082c401f81506c10100fc008,
  0x3f02a8e82020ea008204e9b04041c200fc09b2a08083])))) (.fork (.fork (.tip (readGen
  [0x2a50a0e9b58b0a88] 4 132
  [0x2401f8158741010438041026ca8202081007e05528040403f010409d36080807a0208154a01010078007,
  0x820541b04041b500fc0ac5008082])) (.tip (readGen [0x2c36a0e9d54a8a88] 9 138
  [0x160208154a010105d4041026ca82020b9007e0541504040c900fc0aa2a080811e01f813a541010220006,
  0x10409d3608084]))) (.fork (.tip (readGen [0xb0d9b54a8e9d50a0a8a] 13 143
  [0x7e0562a04040f5500609b03041000278002])) (.tip (readGen [0xa8ea836b0a86] 7 135
  [0x4041f501040ac5008e9b040816f00fc0ac500951d040814601040a83608081ee01f8154a01010250006,
  0x3f02a8a82020fe808204d95]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2c366ca84] 2 130
  [0x1f815054101063004102b0a820207d00820541b04040b500fc0a83a08080280208154741010034005])) (.tip
  (readGen [0xb0e9d50a0d9b54a8a8a] 10 139
  [0x820562a040420d00fc09d2a080840c01f815874a83020af007e04e9b2a0c0812e020813a6c101024c007,
  0x208158a8101084404102a94020210700]))) (.tip (readGen [0x6d42858b0a86] 3 131
  [0x8201f81586c101066403f026ca8202089807e0561d040411100fc0aa3a080821e01f8150741010434006,
  0xfc0ac3608083]))) (.fork (.tip (readGen [0xa0eac366ca86] 8 137
  [0xd4020815854101031803f026ca820205c808205415040408e01040aa50080811a020813a541010218009,
  0x20813a6c101074003f02a8a82020d5808205615040412800fc0aa3a08081])) (.tip (readGen
  [0xb0d9b50a0a86] 3 131
  [0x7601f813654101066403f0274a82020c7007e0551d040418d00fc0ac2a080822601f81507410101dc006,
  0x1040ac5008083])))) (.fork (.fork (.tip (readGen [0x2c367552a50a0a88] 11 140
  [0x20f7007e05528046ca82040af80820541d04040f100fc0aa5008e9504080d85405f9b02fc10000b8005,
  0x1f813674a83])) (.tip (readGen [0xa8ea836b0a86] 10 139
  [0x40420100fc0ac5008083e401f81587410102d004102a94023654102025c04102b0e82365410200b4006,
  0x410274a8202107008205415]))) (.fork (.tip (readGen [0xa152a3ab0d86] 8 137
  [0x3002081585410103a804102b140202066808204d9504040bf00fc0ac54080804601f8154a01010088009,
  0x2081546c101079c04102a8a82020c980820551d040412800fc0aa5008082])) (.tip (readGen
  [0x2836b152a3a74a88] 6 134
  [0xc801f8158a0101075c04102a8e82020e580820551504041a000fc09d3608082f401f81505410103a0008,
  0x4102a8d82020fc00820551504041f401040ac2a08083]))))) (.fork (.fork (.fork (.tip (readGen
  [0xa0eaa58b0d86] 11 141 [0x3f0274a820206e007e0562a04040d901040ac2a080813201f813a5410100bc004]))
  (.tip (readGen [0xa0e9d58b0d86] 7 135
  [0x3a05f9b02fca817e100018a01f813a6c10101bc04102b14023a54102015804102b0e823654102001000e,
  0x365418104b803f02b14020209680820552c500c0824e0208158a94030209200820562a3a0c0822ea80bf,
  0x820562a0474d82040f0007e04e9b04b0a82040e7007e05515040417900fc0ac5408d95040815100fc09d,
  0x1f815474d83020f280]))) (.fork (.tip (readGen [0xb14283a74d86] 3 131
  [0xa02081506c101040004102a8e820205e80820561504040b700fc0aa36080815a02081506c10100d8008,
  0x3f02a0a82020da008205628040413b010409d3608082])) (.tip (readGen [0xa0eac36a8a86] 10 139
  [0x1f015454101035c03f02b150202049807e05528040409201040ac5008080be01f813a541010144009,
  0x1f813a6c101084403f0274d8202106807e0552804041ae010409b2a08083])))) (.fork (.fork (.tip
  (readGen [0x2c3aa0d84] 6 134
  [0x20e58082056280474d82040b38082056280474d8204091807e04e95040404601080ac3a6c181009c008,
  0x820551d04041e401040ac5408083bea00c13a05f1b02fc180076c03f02b0a82])) (.tip (readGen
  [0xa0e9b58b0a86] 10 139
  [0x474d82040af00820551d04040e200fc09b2a08081ae02081506c10102ec04102b1502365410200b0007,
  0x2081546c101060004102b1402020b6807e0562a]))) (.fork (.tip (readGen [0xb0d9b50a152a3a74a8a]
  10 139 [0x3f02a8a8202078007e0541504040ef01040ac5008081da020813654101038c004])) (.tip
  (readGen [0xb0e9d50a0d86] 11 141
  [0x4102a8a820210900820552804041ee00fc09d2a08082be01f813a6c1010360004])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x1d54a942858b0d88] 4 132
  [0x7801f815074101045003f026ca8202087008205615040407800fc0ac3a080806e0208154a01010080006,
  0x1040a83a08082])) (.tip (readGen [0x2854a8e9b58b0a88] 6 134
  [0x2081546c101067c03f02a94020208f007e0561b04040f600fc09b2a080819601f815474101030c005]))) (.fork
  (.tip (readGen [0xa8eac36a0a86] 13 143
  [0x41026ca82020fe007e0552804040f500fc0aa5008e95040806201040aa507418100c4004])) (.tip
  (readGen [0x1d54a942836b0a88] 7 136
  [0x4401f8158541010560041026ca82020a080820561d04040d0010409d3608081060208154a01010200006,
  0x1040a83a08083])))) (.fork (.fork (.tip (readGen [0xa0eac54a8d86] 8 137
  [0x1f813a6c101079804102a0a82020c1008205515040417100fc0aa36080818c01f81546c1010174005])) (.tip
  (readGen [0xa8e9d50a0d86] 8 137
  [0x208158a8101079c04102b0e82020f1008205528040415d00fc0ac2a080829601f81586c101008c005]))) (.fork
  (.tip (readGen [0x2a58b0d9d50a0a88] 12 142
  [0x4102b0e820207a00820562a04040dd5005f9b02fc10000c0003])) (.tip (readGen [0xb0e9d50a0d86] 8
  137 [0x20815474101079804102a9402020f080820541504041cf00fc09d2a080825e020813a6c1010318005])))))
  (.fork (.fork (.fork (.tip (readGen [0x1d50a0d9b58b0a88] 4 132
  [0x3401f813a5410101ac041026ca8202029008204e9b040403f01040ac50080807c0208154a010100f4009,
  0x1f815874101070c03f02a0e82020e1007e0551d04041b200fc0ac3a08083])) (.tip (readGen
  [0xa8ea858b0d86] 5 133
  [0xfc0ac50080827a0208158a810104ac041026ca820208e807e0561d040403900fc0aa50741810094008,
  0x4102b0d82020ac80820551d04b0d82040aa807e056150404142]))) (.fork (.tip (readGen
  [0xa152a3a74d86] 3 131
  [0x1f815854101070004102a8e820209d80820551b040413a01040ac50080817a02081586c1010044005])) (.tip
  (readGen [0xa8eac36a0a86] 5 133
  [0x7c02081365410106e404102b1402020c8007e05628040414200fc0aa5008080b001f815074101014c008,
  0x41026ca82020ea80820551504041c8010409d2a08083])))) (.fork (.fork (.tip (readGen
  [0x2a50a0eac366ca88] 6 134
  [0x1f815054101069c04102b0a82020b400820541d04040e701040aa5008081160208136541010208005])) (.tip
  (readGen [0xa0e9d54a8d9b58b0a8a] 9 137
  [0x4080ba01040aa506c18102c403f02b140236541020244041026d515060408f00fc0aa3a6c1810198014,
  0x820541d360c082660208136a0a8302095007c04daa5054201035003e026d41506040c900fc0ac500951b,
  0x58a80c12a05f82000bf2c02fd40182740c13606084000b9008205528360c082d8020813aa0d83020a700,
  0xfe01f8154a011d3608103e201f8154a011d3608103e001f813a6c1282a08103d001f8154a011b2a08103,
  0x8204e9b2a0c084160208158a011d360810408020813a6c12a2a08103]))) (.fork (.tip (readGen
  [0x2a3ab0d84] 4 132
  [0x1f81505410106f004102b14020208a00820541b040410701040a83a08082040208154a010101a8005])) (.tip
  (readGen [0x2a3aa0d9b58b0a88] 14 144 [0x4102a94023654102027c001]))))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x6ce9d54a942858b0a8a] 6 135
  [0x2081586c101067003f02a0e820208f807e0561d0404042010409b2a080804c0208154a0101000c005])) (.tip
  (readGen [0xa8ea836b0a86] 9 137
  [0x3b8042026d51506040ec00fc0aa506c181038403f02b14023654102022004102b14025474102019800c,
  0x5008d9504081f700fc0ac5008e9b040817200fc0a8586c181053803f02a161d0604133010409b5054181,
  0x150182a00bf3606095030420008115017e540c1040020300fc0ac500951504081ff00fc0aa]))) (.tip
  (readGen [0xa94283ab0d86] 5 133
  [0x2b140202092808205528040407b010409d3608080da01f813a54101014c03f02b0e8236541020008008,
  0x4102a0a82020df007e0541b040416400fc0a8546c181058c03f]))) (.fork (.tip (readGen
  [0xa94283ab0a86] 7 135
  [0x20a48082055280474d82040a380820541d04040f700fc0aa5008d95040808c5405f950304100020c008,
  0x820541b040417b010409d3609615040815800fc0ac3608082a001f815074d83])) (.tip (readGen
  [0x2c54a8da83a74a88] 9 138 [0x8204e9b04041ff00fc0aa2a08082e402081546c101023c003])))) (.fork
  (.fork (.tip (readGen [0x2a50a0e9b58b0a88] 7 136
  [0xa202081365410104900410274d820206800820541d04040c201040aa50080815e02081586c101020c006,
  0xfc0ac5008082])) (.tip (readGen [0x2a3ab0d9b50a0a88] 6 134
  [0x3e0208154a012c2a081022c01f815054101039c04102a8e825854102009c04102a0e825854102009800d,
  0x51403f0274a82020a2008205628040414301040aa5074181050004102b15020209c807e0561b2a0c082,
  0x4102a8a82020fc008204d9504041a0010409b5854181056803f02a8e823654102]))) (.fork (.tip
  (readGen [0xa8e9b58b0a86] 8 137
  [0xa40208158a01010534041026ca820208c007e0561b04040f801040aa50080817e01f8154741010014007,
  0x7e0541b04041d801040a83a08082])) (.tip (readGen [0xa0d9b58b0a86] 5 133
  [0xaa0208158a0101071004102a8e82020dc80820541d04041b800fc09d3608083120208150741010114007,
  0x7e04e9504041d601040aa3a08083]))))) (.fork (.fork (.fork (.tip (readGen [0x2a3ab0d84] 9 138
  [0x41026ca82020a700820552804040eb01040a83a08081920208150541010220004])) (.tip (readGen
  [0x283ab0d84] 6 134
  [0xfc0aa5008d95040804201040ac5074181009c03f02a94025874102009803f02b0e823654102000c00d,
  0x54080824ca00c13a05f9b02fca817e1000246020815474101032c04102b0a8202045807e04e950404055,
  0x3f02b14023a6c102076c03f02b0e9b060415700fc0a83a6c181055804102b0e95060414000fc0ac]))) (.fork (.tip
  (readGen [0xa0d82] 1 129
  [0x601f81586c10103e403f02b140202054807e04e9b04040a500fc0aa3a080814601f8150741010064006,
  0xfc0ac2a08083])) (.tip (readGen [0xa8ea836b0a86] 8 137
  [0x2801f813a6c10105f403f02b0a82020ae807e0541b04040f801040ac3a08081a40208154741010194008,
  0x3f02b1402020ec00820552804041cd00fc09b2a08083])))) (.fork (.fork (.tip (readGen
  [0xa0eac36a8a86] 14 145 [0x20813a54101027c001])) (.tip (readGen [0xb14283a74d86] 5 133
  [0x1040a83608082cc01f81546c10105916017ea00bf3a0609b02fc200058c04102b14023a6c1020554005,
  0x7e054150404189]))) (.fork (.tip (readGen [0x2854a8e9b58b0a88] 11 140
  [0xfc0aa36080841002081506c101039004102a8e8236541020360003])) (.tip (readGen
  [0x2a58b0e9d50a0d88] 9 138
  [0x20815854101083003f02b1502020f5807e0552804041e300fc09d2a0808268020813a6c1010328005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xb0e9d50a0d86] 5 133
  [0x1040aa3a080818202081547410101c004102b140202036008204e95040404500fc0ac3a6c1810094009,
  0x820561504041ca00fc09d506c181058c03f0274d8202091007e0562a040410b])) (.tip (readGen
  [0x2c3a7542836a8a88] 12 142 [0x7e05528040421300fc09d2a08083f401f813a6c1010184003]))) (.tip
  (readGen [0x6d4283a7552a58b0a8a] 5 133
  [0xfc09d36080823201f8158a0101010404102b150202020007e05528040401f01040ac50741810008009,
  0xfc0ac36080836c01f81586c101069003f026ca8202092807e0561d040411d]))) (.fork (.tip (readGen
  [0x2c36a0e9d54a8a88] 11 140
  [0x24a80c1500609b0304a818210002ec020813a5410103c403e02a941506040d801040a83a5418100b8005,
  0x1f8154a011d3608104])) (.tip (readGen [0xb0d9b54a8e9d50a0a8a] 8 137
  [0x9601f81587410104e004102a8a8202075008205528040408700fc0aa3a080810c01f815854101008c00a,
  0x10409b2a080839a020813a5410106ac04102a9402020ca00820562a0404193010409b2a08082])))) (.fork (.fork
  (.tip (readGen [0xb0d9d50a0a86] 5 133
  [0xfc0aa3a08080b001f8158a0101015003f02a940202029807e04d95040404501040ac3a54181009400a,
  0x7e04d9504041b8010409d2a08082cc02081587410104fc03f0274a8202091007e04e95040407b])) (.tip
  (readGen [0x2a50a0e9b58b0a88] 9 138
  [0xd80208158a010105ac04102a0e82020a7008204e9b040413100fc09b2a08082540208136541010324007,
  0x820541b040417e01040aa5008082]))) (.fork (.tip (readGen [0x28367552a58b0a88] 9 138
  [0x980208154a010104d404102b140202098807e0562a04040b2010409b2a0808096020813654101009000a,
  0x1040ac3a0808406020813a54101078c03f02b0e82020e9007e04e9b040416b00fc0ac3a08082])) (.tip
  (readGen [0xa8ea836b0a86] 10 139
  [0x40417700fc0aa500961d040815e00fc0aa3608081c601f81587410102d003f02a94023654102025c007,
  0x1f8158a8101076804102b1402020e9808204e9b]))))) (.fork (.fork (.fork (.tip (readGen
  [0xb0e9d50a0d86] 3 131
  [0xa01f813a5410100f003f0274d820201b007e0551d040403400fc0aa5008080660208158541010058008,
  0x3f02b140202084807e0561d040410800fc0a83a08082])) (.tip (readGen [0x28367552a58b0a88] 9 138
  [0x9801f8154a010104d003f02b140202099807e05628040413101040ac540808164020813654101012c00a,
  0xfc0ac3a080840801f813a54101078c04102b0e82020e9008204e9b040416b01040ac3a08082]))) (.fork (.tip
  (readGen [0xa0d9d58b0a86] 10 139
  [0x3a6c10105b404102a9628060415e01040ac5008d9504080db01040ac5408081680208158a010102cc006,
  0x1040aa3a08083b402081])) (.tip (readGen [0xa8e9d50a0d9b58b0a8a] 5 133
  [0x3c02081546c101047004102a8a8202038007e04d95040405801040aa3a080808a01f813a6c101010c009,
  0x1f8154a0101075403f02b1502020e2807e0562804041b300fc0ac5408083])))) (.fork (.fork (.tip
  (readGen [0xa8e9b58b0a86] 3 131
  [0x2081506c10106c003f02b140202087807e04d9504040fc01040a83a08080e80208154a0101004c005])) (.tip
  (readGen [0xa0e9d54a8d9b58b0a8a] 10 139
  [0x20813a6c101081403f02a8d820205d807e04d95040409200fc09b50541810178004]))) (.fork (.tip
  (readGen [0xb0d9b54a8e9d50a0a8a] 12 141
  [0x4081fa500609b02fc10003d003f02a961d06040dd00fc0aa58a0181027004102b15023a541020184005,
  0x1040ac5408d95])) (.tip (readGen [0x2a3aa0d9b58b0a88] 11 140
  [0x20f7007e056283a0c082c00208158a0101039404102a94023654102037804102b14023654102026c006,
  0xfc09d2a080841e021013aa0a83]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2a3ab0d84] 2 130
  [0xf602081506c10102a8041026ca8202039007e05528040401000fc0ac2a080801a01f815074101002c006,
  0x1040ac5008081])) (.tip (readGen [0x2836b0e9d54a8a88] 9 138
  [0x1601f813a54101081003f02b0a82020f1808204e9504041d200fc0a82a08083a2020813a6c1010244008,
  0x4102b150202108007e05528040420c00fc0ac5008084]))) (.tip (readGen [0xa962c3aa0d86] 5 133
  [0x4a020813a54101046403f02a940202085807e05628040406d01040ac5408080d8020813a6c10100e4009,
  0xfc0ac2a080832c01f815874101056404102b151d0604155010409d3608082]))) (.fork (.tip (readGen
  [0x2c36a8e9d50a0a88] 11 140
  [0x21040082055280474a82040bb00820551d046ca82040af807e0552804040f101040a8547418100b8006,
  0xfc09b3a541810848041026ca82])) (.tip (readGen [0x283a7552a36b0a88] 4 132
  [0x62020813654101063c04102a9402020c5807e0551b040418800fc0ac36080822401f81505410102e0007,
  0x820562804041b5010409d3608083])))) (.fork (.fork (.tip (readGen [0xb0d9d50a0a86] 10 139
  [0x3674a83020f6007e04d9504040b300fc0aa3a080811401f8154a011d2a08100bc01f8154a01010130005, 0x1f81]))
  (.tip (readGen [0x2a3aa0d9b58b0a88] 9 138
  [0x1602081545410107fc03f02a9402020f8007e0541b040414e00fc0a83a080826601f8136541010220006,
  0x10409d2a08084]))) (.fork (.tip (readGen [0xa0eaa58b0d86] 10 139
  [0xfc0ac2a080812601f813a54101013804102a94023a5410200b55017ea00bf3605f9502fc20000b0006,
  0x20813a6ca83020af007e0562a04040d7])) (.tip (readGen [0x2c3a75428366ca88] 6 134
  [0x3a6ca83020a000820551d04040e8010409d36080811601f81585410101b803f02b0d823a54102000c009,
  0x20815054101072c03f02a94023a54102067003f02a8a82020cc008204eac2a0c082ae01f81]))))) (.fork (.fork
  (.fork (.tip (readGen [0x7542858b0d86] 9 139
  [0x7e0561d04040d401040ac2a080812c02081547410100ac003])) (.tip (readGen [0xa94283ab0d86] 10
  139 [0xfc0a82a0808124b00bf5405f9d0304d817e10000bc020813a54101013004102b14023a5410200b4009,
  0x3a6c10107b403f02a94023a6c10207b003f02a0a82020d70082055280474a820406d807e0552804040d7, 0x2081])))
  (.fork (.tip (readGen [0xa8eac50a0d86] 3 131
  [0xf801f81546c10102f404102b0a820205b008204e9b04040ad01040aa50080806802081507410100cc009,
  0x1f81505410106c004102b14020209d007e05628040410601040a83608081])) (.tip (readGen
  [0xa0eac36a8a86] 9 137
  [0x24004102a9415060408f01040ac5408e95040808901040ac5008e95040805001040aa3a541810128014,
  0x2a05f825454101035004102b151506040ca01040a85454181032404102a9628060409101040aa5854181,
  0x5405f9d02fca817e10002ea02101546ca83020b6007e04eaa2a0c081d60210158a012a2a08101ac6c0bf,
  0x3a6ca83020f8807e04e9b2a0c083e0a80bf500609b02fca817e10003580208154a011b2a08102fcb00c1,
  0x208158a011d36081042001f8158a811d36081041801f8154a011d36081041601f81])))) (.fork (.fork (.tip
  (readGen [0xa152a3ab0d86] 5 133
  [0xc601f8158a010104ac04102b15020208a807e0551d040407b01040aa3608080e001f8154541010160007,
  0x1040a82a08083900208154741283608102])) (.tip (readGen [0x2a50a0e9b58b0a88] 9 138
  [0x2081506c10105c804102a0e82020a7008204e9b040413300fc09b2a08081920208154a010102c4005]))) (.fork
  (.tip (readGen [0x2854a8eac366ca88] 9 138
  [0x2081545410107dc03f02a940202077007e0541504040ec00fc0ac2a08081d60208136541010384006,
  0xfc0aa3608084])) (.tip (readGen [0xb0e9d50a0d86] 10 139
  [0xfc0aa2a080841aa80c15005f9b02fca818210003d801f813a5410102cc03f02a94023a6c1020178004]))))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x7552a50a0d86] 3 131
  [0x208154a0101042004102a0e8202083008205615040407600fc0ac3a080806602081586c1010070005])) (.tip
  (readGen [0x75428366d52a58b0a8a] 7 135
  [0x2068807e0552c500c081a001f8158a811d36081018801f815874101025004202b15023654102015800f,
  0x920208158a81283a081028c01f81365410104dc04102b1528060412e00f809b3a54181049c03f02a9402,
  0xb801f8154a012c3a081034401f01587411b2a081032401f8154a011d3608102a201f8154a012c3a08102,
  0x208154a011d2a08103c001f8158a811d2a08103]))) (.fork (.tip (readGen [0xa0eac36a8a86] 13 143
  [0xfc0ac5408e95040809e58060aa02fce817e540bf080006201080aa3a5418100c4003])) (.tip (readGen
  [0x7542836b0a86] 5 133
  [0x585410205540410274d820204080820561d040404500fc09b5854181009403f02a9402586c102000800a,
  0x3a54101072804102a0e82020e200820561d04041b801040aa3a080833c01f8154a0101066c03f02a0e82,
  0x2081])))) (.fork (.fork (.tip (readGen [0x283ab152a366ca88] 6 134
  [0x20815454101069404102a0a82020bd008204e9b04040e801040aa360808116020815854101016c005])) (.tip
  (readGen [0x2a3aa0d84] 7 136
  [0xc001f8154a0101057003f02b1402020ad807e0541d040415800fc0ac2a080829201f81586c1010084007,
  0x820562a04041e501040ac3a08083]))) (.fork (.tip (readGen [0x283ab0d84] 13 144
  [0xfc0aa2a08080c4020813a5410100c4002])) (.tip (readGen [0x2836a8e9d58b0a88] 11 140
  [0x20bc00820562a3a0c082c00208158a012a3a08102be0208158a8101039403f02b140236541020378007,
  0x8205628040420801040aa58a018107e40410274d82]))))) (.fork (.fork (.fork (.tip (readGen
  [0xa0eac54a8d86] 5 133
  [0x274d8202038007e05615040405a00fc0aa2a080808601f8158a010100ec04102b0e82546c102009400b,
  0x1040aa5008082c80208154a0d83020b180820551b040412200fc09d36080818202081546c10101ec03f,
  0x7e0551b0404166])) (.tip (readGen [0x2a3aa0d84] 4 132
  [0x8c020815474101055003f02b0d820209e00820562804040be00fc09d36080815c01f8158a810100d4006,
  0xfc0ac2a08083]))) (.fork (.tip (readGen [0xa0e9d36b0a86] 10 139
  [0x1040aa3608082ee02081586c10105b403f02a8e820207180820562804040bb010409b50541810260005])) (.tip
  (readGen [0xa8ea836b0a86] 7 135
  [0x40812000fc0ac3a08081a202081547411b2a081010801f8158a8101012004102a8e82586c102001000f,
  0x2fc200052403f02a941d060414700fc0ac500951d040814600fc0a83a08d95040814100fc0aa500961b,
  0x6041e0010409d5454181073804102a94023654102064804102b14023a6c10205bd6017ea00c13605f95,
  0xfc09d2a080841201f81545410107f40410275615])))) (.fork (.fork (.tip (readGen
  [0xa0eac366ca86] 5 133
  [0xfc0aa2a08080fe01f81505410101f403f02a94020203e007e05615040407b00f809d5854181009400b,
  0x20e5007e0541504041a601040ac2a08082cc01f813a5410104fc04102a8e8202073008204d950404081,
  0x410274d82])) (.tip (readGen [0xb152a366d4283a74a8a] 7 135
  [0x201f81545410105ec04102a8d825854102031404102a8d825054102023003f02a8d823a541020210008,
  0x20813a6c10107f40410274d825854102079403f02a8e9b06041ce00fc0ac5008083]))) (.fork (.tip
  (readGen [0xb0d82] 3 131
  [0x2081505410106ec03f02b14020208980820541b040410501040a83a080820002081547410103f0005])) (.tip
  (readGen [0xa8e9d50a0d9b58b0a8a] 13 143
  [0x4102a9402020fe007e04d9504040f5010409b3a54181018803f02a8e82365410200c4004])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa0e82] 1 129
  [0x4a020815854101019c0410274d820200c80820561b040400f00fc0aa3a080801001f8154a0101001c006,
  0x1040a83608081])) (.tip (readGen [0x2a3a7542836b0a88] 11 140
  [0x7e6c0bf04001f900fc0aa5874181057c041026d51506040f3010409b2a08081e401f8154a01010394006,
  0x4102b15023a541020849501]))) (.tip (readGen [0x2a3aa0d84] 4 132
  [0x7802081586c101045003f02b0e8202085008205628040410701040ac50080817c0208154a010102ac008,
  0x3f02b0a82020d880820551d040415400fc0ac3608082]))) (.fork (.tip (readGen
  [0x2c366ce9d50a0a88] 9 138
  [0x2a02fd4017e6c0bf2a05f840004b008204e95040409001040aa3a080811201f8158741010134004])) (.tip
  (readGen [0xa0e9d36b0a86] 3 131
  [0x68020813654101063803f02a8d82020c5007e0541b040418700fc0ac36080822201f81505410102dc008,
  0x3f0274d82020e0807e0551d04041c001040ac5008083])))) (.fork (.fork (.tip (readGen
  [0xa0d9d58b0a86] 7 135
  [0x507418102000410274a8202037807e05628046ca820402b00820551d040404800fc0ac3a6c181001000d,
  0x7e6c0c12a060840009700820562a04040d101040ac5008e9b04080c401040ac5008e9b04080af00fc0ac,
  0x7e0562a0474a82040f00082056280474a82040ee00820562a3a0c0829201f8150b0e83020a32a02fd401, 0x0]))
  (.tip (readGen [0xa0d9b58b0a86] 8 137
  [0x20813a54101073c04102a8e82020a5007e0541d040412f010409b2a080810a02081506c1010014005]))) (.fork
  (.tip (readGen [0x283ab0d84] 9 138
  [0x1f81547410103ac03f02a940202064808204d9504040b101040a82a080811e01f813a541010128005])) (.tip
  (readGen [0xa8ea836b0a86] 5 133
  [0x88020813a6c10106d803f02b1502020d9808204d95040414200fc0ac36080823a01f8150541010380008,
  0x3f02b1402020ea807e0551504041cc00fc0aa3a08083]))))) (.fork (.fork (.fork (.tip (readGen
  [0x1d54a942858b0d88] 7 136
  [0x2081586c101056003f02b0a82020a080820561d040412401040a83a080822e01f8154a010100a4005])) (.tip
  (readGen [0xa0eaa58b0d86] 7 135
  [0x4080af01040ac5454181023003f02a961b060405c00fc0ac5408e95040805601040ac547418100a4011,
  0x304200049c03f02a9628060412401040ac3a08d95040812000fc0aa500961d040811700fc0ac5408d95,
  0x5409415040817301040aa5008d950408151010409d2a080826e0208158a810104b54017e740c13606095,
  0x1f8154a011d3608103c00208158a811d3608103ba01f81585410106a404102b0e95060419200fc0ac]))) (.fork
  (.tip (readGen [0xa0e82] 3 131
  [0xe02081506c10104ec03f0274d820208400820551b04040a801040ac36080806c01f81586c1010074006,
  0xfc0ac2a08083])) (.tip (readGen [0x2c366d4283a74a88] 6 134
  [0x2a16150604167010409d3654181051403f02a0a8202045807e05628040407e010409d5854181009c00a,
  0x4041f800fc09d360961504081db01040aa2a080834e02081546c10105e803f02b1402365410205b8041,
  0x7e0551d])))) (.fork (.fork (.tip (readGen [0xa0d9b58b0a86] 10 139
  [0x820551d04041d300fc09d36080817602081507410102cc003])) (.tip (readGen [0x283ab0d84] 6 134
  [0x7e0561d360c082ae020813654101030c03f02a0a820203f007e0551b040405b01040ac5074181009c009,
  0xfc0ac5008e9b04081db00fc0a8365418105b804102a9402020b42c03055017ea00c13a05f84000b380]))) (.fork
  (.tip (readGen [0x2854a8eac366ca88] 6 134
  [0x2a0a82020fc00820551d04b0a82040b3807e04d9504040f600fc0aa3608081d00208154a0101039c005, 0x3f]))
  (.tip (readGen [0x2c54a8e9d50a0d88] 9 138
  [0x4102a0a82020ff807e0551504041f001040aa3a08083d402081546c10103ac004])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x2c3a75428366ca88] 4 132
  [0x9201f813a54101066803f02b0a8202035807e04e9b040405901040aa3a08080300208154a0101005c006,
  0xfc0a82a08083])) (.tip (readGen [0x2a3a7542858b0d88] 7 136
  [0x4e01f813654101048003f02a94020208b807e0562a04040cc01040aa3a080805201f8154a01010084008,
  0x4102b0a82020c900820561b040415c01040ac3a08082]))) (.fork (.tip (readGen
  [0x2c366ce9d50a0a88] 10 140 [0x820561d04040db00fc09d2a080813001f815474101025c003])) (.tip
  (readGen [0x2836b0e9d54a8a88] 6 134
  [0x2a0e95060419c01040aa5008083300208158a0101065c03f0275615060415a00fc0aa3a54181051400b,
  0xe8020815854101077c03f02a8a82020e5808204e9504041ba00fc09d36080834e01f813a541010680041,
  0xfc09d2a08083])))) (.fork (.fork (.tip (readGen [0xb0d9d50a0a86] 8 137
  [0x8e020813a54101031803f02b0e8202043007e0541d040408501040aa5008080ae0208158a0101012400b,
  0x40419300fc0ac54080827002081365410104c00410274a8202094007e04d9504040d3010409d2a08081,
  0x820551d])) (.tip (readGen [0x2c50a0d84] 7 136
  [0x4102a0e82020ee007e0551d040415b00fc0a82a080828c01f81506c10100a0004]))) (.fork (.tip
  (readGen [0xa0e9d58b0d86] 10 139
  [0x5008081ae020815454101017c04102b1528060405e00fc0ac5408e95040802d01040aa58a018100b0007,
  0x82056280474d82040f6007e04d95040416d01040ac])) (.tip (readGen [0x28366d62c3a74a88] 6 134
  [0x60415600fc0ac5008e950408145010409d36094150408123010409d3608080fc02081505410101b8009,
  0x208158a0a83020ed80820551d04041d700fc0ac50080839601f815454101065c0410275415]))))) (.fork (.fork
  (.fork (.tip (readGen [0x283ab0d84] 4 132
  [0xa401f81365410100fc04102a8d820201d008205628040403801040aa50080806e020815874101008000b,
  0x40416200fc0ac50080824201f81547410103f804102a8e8202035007e05615040405900fc09d2a08080,
  0x820541b])) (.tip (readGen [0x7552a58b0d9b50a0a8a] 7 135
  [0x40814900fc0aa50080826e0208158a811b2a081025c020813654101034403f02b14023654102034000a,
  0x3a54181078003f02b0e823654102068803f02b14023a5410205a403f0274d95060415100fc0ac3a08d95,
  0x7e0561d04041f5010409b]))) (.fork (.tip (readGen [0x2a3ab1428366ca88] 4 132
  [0x3a020815854101041c03f02a8d820206f807e04e9b04040b800fc0aa50080803001f815074101005c006,
  0xfc0a82a08083])) (.tip (readGen [0x283a7552a36b0a88] 6 134
  [0xfc0aa2a08082f402081586c101053c04102a8e9b0604145010409b2a080828801f8158a81010110007,
  0x3f0274d82020dd00820562804041b7])))) (.fork (.fork (.tip (readGen [0x1d54a942836b0a88] 4
  132 [0x8602081507410106c404102b0d8202087007e04d95040407800fc0ac3a080807a020813a54101005c006,
  0xfc0aa5008083])) (.tip (readGen [0x2c36a0e9d54a8a88] 12 142
  [0x1f813a6c101084c04202a941506040da00fc09d2a080813801f8154a01010184004]))) (.fork (.tip
  (readGen [0xa152a3ab0a86] 7 135
  [0x7e0552804040f700fc09b2a08081d202081547412c36081018802081546c1010250004])) (.tip (readGen
  [0xb0d9b54a8e9d50a0a8a] 9 137
  [0x3a5410205d403f02a961506040eb01080aa3654181038403f02a9628060408801040aa5874181012800a,
  0x40820300f809b5454181080150182a00bf3606095030420007dc03f02b1502365410207c003f02b1502,
  0x1040aa5008d95040820401040aa5008d95]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2a50a0eac366ca88] 4 132
  [0x402081506c10102e004102a94020203d007e04e95040407801040aa5008080b2020813a6c101005c007,
  0x7e05415040418f01040ac2a08082])) (.tip (readGen [0x2836b0e9d54a8a88] 11 140
  [0x50080841e01f815874a83020b0007e04e9504040e500fc09d3654181026c04102a94023a6c1020264005,
  0xfc0ac]))) (.tip (readGen [0x6ce9d54a942858b0a8a] 5 133
  [0x1040a83a080823a020815874101010403f02a9402365410200956017ea80c13605f9502fc2000008005,
  0x7e0561b040419b]))) (.fork (.tip (readGen [0x2c366d4283a74a88] 9 138
  [0xd801f815854101035803f026ca820205d007e05515040409100fc0a82a080812001f8158a0101023c006,
  0xfc0aa3a08081])) (.tip (readGen [0x2c366d4283a74a88] 4 132
  [0x7a01f813654101068c04102a8a82020c7808204e95040413e00fc0ac2a080824201f81505410101e8008,
  0x3f0274d82020e4807e0551d04041c701040ac5008083])))) (.fork (.fork (.tip (readGen
  [0x2a58b0d9d50a0a88] 11 140
  [0x2a08102be01f81587410103c9401826c0bf04000dc00fc0ac5408e9504080d800fc0aa58a018100b8005,
  0x1f8158a811b])) (.tip (readGen [0xa8e9b58b0a86] 10 139
  [0xfc0a83608083a601f8154a0101038804102a0e8236541020178003]))) (.fork (.tip (readGen
  [0xa152a3ab0d86] 10 139
  [0x2077807e0551d04040d75405fa802fcd817e540bf08000d501040aa2a080811401f8154541010144005,
  0x3f02b0a82])) (.tip (readGen [0xa0dac3a74a86] 8 137
  [0xfc02081585410107a404102a0a82020e800820562804041cf00fc09d36080811c020813a541010194007,
  0x7e05515040420a00fc0aa3a08083]))))) (.fork (.fork (.fork (.tip (readGen
  [0x2c367552a50a0a88] 12 142
  [0x8204d95040416101040aa5008081ba01f8154a011d2a08101b40208150741010270004])) (.tip (readGen
  [0xa0d9d58b0a86] 8 137
  [0x640208158a010104c004102b140202097808204e9b04040b001040ac3a08080ca01f8136541010124008,
  0x3f02a8e82020f7808204e9504041e900fc0ac5408082]))) (.fork (.tip (readGen [0xa0e9d54a8d86] 5
  133 [0x1f81585410106d803f02b1402020b2007e04e9b040415901040ac54080807602081586c10100e4005]))
  (.tip (readGen [0x2c36a0e9d54a8a88] 11 140
  [0x2a0c081b20210154a0a830206c0082056280474a820404d808205528040406000f80a83a5418100b8009,
  0x4109007e04e9b040420f58060aa02fd4017c740bf2a05f85000bb0082055280474a820406f007c05528,
  0x82055280474d82])))) (.fork (.fork (.tip (readGen [0xb0e9d50a0d86] 7 135
  [0x58a010101bc03e027551b060405c010409d3654181015804202b0e9b060402901040a83a6c18100a0012,
  0x40812700fc0aa5008e9504080d000fc09b3a5418102bc03f02a8a820205000820561d2a0c0810001f81,
  0xb80208150a8e83020ad807e0561d2a0c0828e020815074a83020a3008204e9b040412d01040ac5408e9b,
  0x82540c10a001dd5405fa802fce817c6c0bf2a05f85000ee007c04e9b04a0a82040b9807e0562a3a0c082,
  0xb00c1540609d0308d81])) (.tip (readGen [0x283a74d9b58b0a88] 7 136
  [0x3f026ca82020b980820551b040416f00fc09d36080828c02081506c1010310004]))) (.fork (.tip
  (readGen [0xa8eac366ca86] 10 139
  [0x2a0d820210080820541504040f001040aa5008081de020815054101025403f02a0e8258541020178005, 0x3f]))
  (.tip (readGen [0x2c3a7552a50a0d88] 12 142
  [0x1040a82a080842601f813a54101058404102a94023a6c1020368003])))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0xa0e9b58b0a86] 5 133
  [0x40408100fc0aa50080808201f81587411b2a081004a01f8158a8101007c04102a940258741020008008,
  0x10409d360808370020813654101048804102a8e820208e00820561b])) (.tip (readGen [0xa8e9b58b0a86]
  7 135 [0x3605f9502fc200030804102a8e82365410200a004102b14023654102008403f02b14025474102001000a,
  0x5bc04102a0d95060415b01040a83a08082a002081586c10103dc04102a94023654102033150182a00bf,
  0x820541b04041a101040a83a6c181]))) (.fork (.tip (readGen [0xb0d9b54a8e9d50a0a8a] 14 145
  [0x208158a8101027c001])) (.tip (readGen [0x2a3a7542836b0a88] 6 134
  [0x36b0a830208b007e0551b04040f600fc0aa2a08081d001f8158a8101011c04102a8e82586c102000c00c,
  0x67c04102a151d060419c010409d2a080833001f81547412c2a08102ae02081547411b2a081028002081,
  0x8204e9b04041a501040aa5008083400208158a8101])))) (.fork (.fork (.tip (readGen
  [0xa94283ab0d86] 11 141 [0x3f0274d82020f7007e05415040417601040aa5008081b001f813a5410100b8004]))
  (.tip (readGen [0x75428366d52a58b0a8a] 11 141
  [0x1f81587410107e403f02a9402020b0007e0562a040415f00f809b2a08081b801f81365410100bc005]))) (.fork
  (.tip (readGen [0x2c36a8e9d50a0a88] 12 142
  [0x7e0562a04040f400f809d5454181036803f02b15020204e808204e95040409a01040ac547418100c0005, 0x0]))
  (.tip (readGen [0x2c3a7552a50a0d88] 9 138
  [0x2a0e82020f400820562804041e301040ac2a08083a201f813a5410104c404102a94023a6c1020350005, 0x41])))))
  (.fork (.fork (.fork (.tip (readGen [0xa0d9d58b0a86] 5 133
  [0xfc0ac3a54181055404102b15020208c807e04e95040406c010409b2a08080a8020813a6c1010100008,
  0x20815874101071004102b1402020dc007e0551d04041b3])) (.tip (readGen [0xb0d9b50a0a86] 5 133
  [0x2a8e82020a1007e0541d040413f00fc09d2a08080fa020815874101015003f02a0e8258541020094008,
  0x7e04d9504041c400fc09d2a080834c020815474101064003f]))) (.fork (.tip (readGen
  [0xa8eac50a0d86] 5 133
  [0x3aa8d83020b180820562804a8e82040aa807e0541b040413d00fc0ac2a08081c001f8154a01010304007,
  0x7e0541504041d500fc09d3608082c802081])) (.tip (readGen [0x2c36a0e9d54a8a88] 6 134
  [0x58a010105100410274a82020a1808205515040407e01040a83654181010804102b0e825054102009800b,
  0x7e04d9504041b700fc0ac50080834e020813a6c101065c03f02a8d95060416e01040a82a08082d001f81,
  0x4102a9402020df80])))) (.fork (.fork (.tip (readGen [0xb0da83a74a86] 7 135
  [0x2a0c082de0208154a0a83020b4807e05415040412d00fc0ac5008e95040808400fc09d505418100a000a,
  0x40e7007e0551504041a800fc0aa360808302b00bf54060a80304e81826c0c12a06086000b9807e0551b,
  0x8204e9b04a0a82040ee007e056280474d82])) (.tip (readGen [0xa0e9d54a8d9b58b0a8a] 10 139
  [0xfc09b2a080835c01f8154a0101060004102b1402020bb807e0551b04040bb010409b50541810178007,
  0x410274d82020f9008204e9b04041d3]))) (.fork (.tip (readGen [0xa152a3ab0d86] 5 133
  [0x2a8e82506c102058c03f02a94020209e807e04d95040411c01040ac2a08081cc01f81546c1010304007,
  0x1040a82a080839001f8154741010598042])) (.tip (readGen [0x2836b152a3a74a88] 9 138
  [0x4102a8a8202102007e05415040420000fc0ac5008083fe02081546c10103b0004])))))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa8e82] 1 129
  [0x2081506c101028c04102b0a820203200820561b040400a01040aa500808010020815074101001c005])) (.tip
  (readGen [0x2a3ab1428366ca88] 11 140
  [0x2081507412c2a08103dc0208154a0d830207980820541504040e501040a83654181026c004]))) (.tip
  (readGen [0x283a7552a58b0d88] 4 132
  [0x140208154a0101040c04102b140202081007e0561b04040ae01040ac54080807001f8158a010100dc00a,
  0xfc0ac2a080831e02081587410104f003f02b0e820208a008204d950404112010409d3608082]))) (.fork (.tip
  (readGen [0x283ab0a84] 6 134
  [0x1040a83a6c181051404102a8e820207b007e0561b04040c300fc09b2a08081160208154a01010208007,
  0x7e0551b04041a5010409d36096150408157])) (.tip (readGen [0x2c54a8da83a74a88] 8 136
  [0x2a8d825054102031c04202a8d825054102031804102b1402546c102023803f02a8d823a54102021400c,
  0x5005f9d02fcd817e100030401f81545410105f003f0274d825454102052804102a8d82505410204a0041,
  0x82056280474d82040ff008204e9b04a0a82040f3808404e9b04a0a82040f3007c0551d360c0839eb00c1, 0x0]))))
  (.fork (.fork (.tip (readGen [0x2a50a0e9b58b0a88] 6 134
  [0x586c101020950182740bf3605f9502fc200010803f02b0e823654102009804102a94025874102000c009,
  0x3a6c181067003f02b1402020a7808205528046ca8204091807e0541d040411e010409d36080819e02081,
  0x1040ac])) (.tip (readGen [0xb0d9b3a7552a50a0a8a] 8 137
  [0x26ca82020a4008204e95040408d00fc0aa50080810c01f815874101015c03f02a9402585410200a8006,
  0x20815074101065003f]))) (.fork (.tip (readGen [0x2c54a8e9d50a0d88] 6 134
  [0x820552c3a0c082ae0208154a0e83020ab007e0561504040e801040aa360808196020813a6c101016c00b,
  0x5054101075c03f02a8a82020cf808404eaa360c082ce01f0154a011d3608102ca01f8154b1403020ad00,
  0x208158a012a3a08103b601f81])) (.tip (readGen [0x2836b0a84] 4 132
  [0x860208158a0101070803f02a8e82020d8807e04e9b0404188010409b2a080827c01f81587410100f8008,
  0x3f0274a82020e480820551d04041c601040a83a08083]))))) (.fork (.fork (.fork (.tip (readGen
  [0xa8ea858b0d86] 8 137
  [0x1040ac3a0808190020815854101021c03f02a941d060402a01040aa5008080460208158a01010088007,
  0x41026ca82020a6807e0562a04040cd])) (.tip (readGen [0xa0e9d58b0d86] 5 133
  [0xfc0ac50080824401f81585410101f403f0274d8202036008204e95040405401040ac5074181009400a,
  0x1f815854101069804102a161b060416300f80ac3a6c181055403f02a8e8202095807e0562a0404125]))) (.fork
  (.tip (readGen [0xb0ea836a8a86] 9 137
  [0x35004102a8d823a54102030003f02a8e9506040b200f80ac5408e9b040809100f809d3654181014000f,
  0x7e056280474d82040d6007e056280474d82040ba807c04e9b04a8a820406b0082056280474d825454103,
  0x7e056280474a82040ec807c0562a0474a82040e900820562a04a0a82040e8807e0562a0474d82040d680,
  0xb00bf500609d02fcd817e10004200208158a811d2a08104060208158a8a83020f180])) (.tip (readGen
  [0x2a3aa0d9b58b0a88] 8 136
  [0x1040aa3a08d95040808501040ac500951d0408065010809b5054181008803f02a8e82506c1020014019,
  0x507418104c804102a941d0604130010809b5054181046003f02a161b06040f800fc0ac5008d950408087,
  0x408171010409d506c18105a8041027541b060415250060950304100052804102a161d060414800fc0ac,
  0x54a011b2a0810326020813a6c12a2a081030401f813a6c10105f0041026ce95060417401040aa5008e9b,
  0x7e055282a0c083cc01f813aa0a83020f0807e04ea82a0c083bca80c15005f9b02fca817e10003b001f81,
  0x1040ac50080840401f8158a012a2a08103fc01f8154a0a83020f380])))) (.fork (.fork (.tip (readGen
  [0xa0eac36a8a86] 13 143 [0x8204e9504040f55405fa802fcd817e540bf080006201040aa3a5418100c4003]))
  (.tip (readGen [0x7552a50a0d9b58b0a8a] 13 143
  [0x1f81507410107f004102a9402365410200c4002]))) (.fork (.tip (readGen [0xa152a3ab0a86] 10 139
  [0x3f02a8d8202103807e04d9504040ef01040a83608081c602081586c1010388004])) (.tip (readGen
  [0x2c3a7552a50a0d88] 9 138
  [0x4102a0a8202105807e0552804041ea00fc09d2a0808266020813a6c1010324004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x2854a8e9d58b0d88] 4 132
  [0x8e0208158a810104f0041026ca820208d807e0562804040fe01040aa3a080807002081546c10100d4006,
  0xfc0ac2a08083])) (.tip (readGen [0x2c3a7542836a8a88] 11 140
  [0x2a080841001f8158a811d2a08103f201f815474a83020af808204e9b2a0c081bc01f813a6c1010180007,
  0xb00bf500608200109008205528040420f00fc09d]))) (.tip (readGen [0x1b50a0e9d58b0a88] 4 132
  [0x1001f813654101048403f02a8e820208d80820562a0404112010409d36080807c01f8158a01010078007,
  0x7e0561b04041a301040ac3608083]))) (.fork (.tip (readGen [0xb0d9b50a0e9d54a8a8a] 10 139
  [0x54a0101024c04102b140202049007e0562a040405f01040ac3a5418100b403f02a9402585410200b0008,
  0x1f81365410105dc0410274a82020780082055282a0c0813002081])) (.tip (readGen
  [0xb0d9b54a8e9d50a0a8a] 7 135
  [0x802101547411b2a081010001f8158a8101013c03f02a8e82585410200a403f02a94025854102008400e,
  0x7e0551d046ca82040a3807e0561d040413700f80ac3654181048004102a8a8202074807e055283a0c081,
  0x54a011b2a0810344a80c15005f9b0304a818210003240208136b0a83020ae008205528046ca82040a480,
  0x10409d2a080835202081])))) (.fork (.fork (.tip (readGen [0x2c36a8e9d50a0a88] 11 140
  [0x2a05f840006f007e0562a3a0c081b801f8154b14030204d808204e95040406001040a8547418100b800a,
  0x58a811b2a08103f202081547411b2a08102be01f8158a810103c803f02a940202078aa02fd4017e6c0bf,
  0x10409b2a080841002081])) (.tip (readGen [0x6d4283a7552a58b0a8a] 8 137
  [0xa4020815874101053403f026ca8202094807e04e9b04040d2010409b2a08081900208158a810102c0008,
  0x4102b0d82020be808205528040415301040ac5008082]))) (.fork (.tip (readGen
  [0x28367552a58b0a88] 8 136
  [0x540609502fc100034803f02b0e823654102021c04102b14023654102015c04102b150236541020124011,
  0x5008d9504081385005f9b030410004c804102b1528060413000fc09b3a5418104a403f02b152806040d3,
  0x3a08d95040819401040ac5008e9b040816a00fc0aa5008e9b040815300fc0aa500961d040814b00fc0aa,
  0x820561d040420200fc0ac3a0951504081fe01040aa5008e9504081e200fc0aa500961d04081cd00fc0ac, 0x0]))
  (.tip (readGen [0xb0e9d54a9428366ca8a] 10 139
  [0x7e05415040420e00fc0a83a080840202081585410107b404102a94023a6c1020260004]))))) (.fork (.fork
  (.fork (.tip (readGen [0xb0d9d50a0a86] 14 145 [0x20815474101027c001])) (.tip
  (readGen [0x7552a50a0d9b58b0a8a] 10 139
  [0x4041f2010409d2a08083da0208154a011b2a08101b601f8158a010102d004102b1402365410200b4005,
  0x7e0541d]))) (.fork (.tip (readGen [0xa0e9b58b0a86] 10 139
  [0x820551d04040e201040a836080817601f813a6c10102cc03f02a940236541020178004])) (.tip (readGen
  [0xa8ea836b0a86] 5 133
  [0x26ca82020c8007e0561b040411d00fc0ac3a080823201f815054101038004102a0e82586c1020008009,
  0x4102a9402020e2807e0551d04041c401040ac500808372020813a541010658041])))) (.fork (.fork (.tip
  (readGen [0x1b58b0a84] 2 130
  [0x2081506c10106bc03f02b140202086008204d9504040fa01040a83a08080e602081547410101c8005])) (.tip
  (readGen [0x283aa8d9b58b0a88] 9 138
  [0x3f0274d82020f8007e04d95040417501040aa5008082e402081546c10102c4004]))) (.fork (.tip
  (readGen [0xa8eac36a0a86] 12 141
  [0x40b08082055283a0c081ba020813aa941508040da540609b0304100027003f02a94023a541020184007,
  0x20813674a8302109807e05528046ca82040fd007e0541d046ca82])) (.tip (readGen
  [0xa8e9d50a0d9b58b0a8a] 10 139
  [0x5474181057803f02a8e823654102036c041026d51506040d500fc09b2a0808114020813654101014400a,
  0x274a8202108808204e95040420d01040ac54080840c0208154a010107c803e027551506041ec00fc0ac,
  0x41]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xb0d82] 1 129
  [0xf202081506c10102a4041026ca8202038807e0541d040400f00fc0ac2a080801801f8154741010028006,
  0x1040ac5008081])) (.tip (readGen [0x2836b0e9d54a8a88] 8 136
  [0x2069008204e9b04b0a8204064007e0562a04040a100fc09d3609415040808d010809d3654181021c010,
  0x474d82040ba007e04eac2a0c082ba02081586c11d2a081029a020813a6c12c2a0810252020815874a83,
  0x50b0a83020ef00820562804a8a82040e78082055280474a82040e68082055280474d82040d5807e05628,
  0x15017ea00c13a05f9b02fc200082803f0274a820210100820542c2a0c083c202081]))) (.tip (readGen
  [0x2c3aa0d84] 4 132
  [0x1401f8158a010101ac03f0274a820201f007e04e9b040403800fc0aa3a080806a01f8158a01010048008,
  0x3f02b0a82020e4808204e9b040412101040ac5408082]))) (.fork (.tip (readGen
  [0xb0d9b54a8e9d50a0a8a] 10 139
  [0x274a820204980820562a040408a00fc0ac5408080a2020815874101013803f02a9402587410200b4008,
  0x1f81587411b2a08102bc01f81545410103bd5017ea00bf3605f9502fc200025c041])) (.tip (readGen
  [0x283a74d9b58b0a88] 6 134
  [0x546c10106dd60182740bf040016e00fc0ac5008e9b040814501040a836080818601f81365410101f8005,
  0x2081])))) (.fork (.fork (.tip (readGen [0x1d58b0d9b50a0a88] 9 138
  [0xac01f81365410102c803f02a8e8202028007e05628040404d00fc0ac54080809601f8158a01010128006,
  0xfc09d2a08081])) (.tip (readGen [0xa8ea836b0a86] 8 137
  [0x9a0208154a0101052c04102b1402020a500820541d040414800fc0ac3a080826401f813654101021c009,
  0x20813a54101082804102a8a82020ff007e0562a04041ef00fc0ac3608082]))) (.fork (.tip (readGen
  [0xa94283ab0d86] 10 139
  [0xfc0aa5008e9b04081ec00fc0a82a0808124a80bf5005f9b02fca817e10000bc020813a541010130004])) (.tip
  (readGen [0xa0dac3a74a86] 5 133
  [0xfc09d2a080838801f813a6c101069803f02a8a82020cb008204eac2a0c082aa02081585410101b0008,
  0x1f8158a0101075803f02a8e82020e6007e0541504041ca]))))) (.fork (.fork (.fork (.tip (readGen
  [0x7542858b0d86] 8 137
  [0x7e0561d04040c701040ac2a080810ca80c1500609b0304a8182100005401f815474101008c004])) (.tip
  (readGen [0x283a7552a58b0d88] 9 138
  [0x58a8101035804102b152806040d400fc0ac2a080812201f8154a012c3a081005601f813a541010090009,
  0x1f813a6c101078c03f02b0a82020d6808204d95040416b00fc0ac50080825401f81]))) (.fork (.tip
  (readGen [0x2c50a0d84] 2 130
  [0x801f81506c10103e804102b0a820205a808204e9b04040ac01040aa3a080815402081507410100c8007,
  0x7e0541504041af00fc0ac5008082])) (.tip (readGen [0x283ab0d9b54a8a88] 8 136
  [0x6040b901040aa5054181023804102a94023a54102021c04102a8e95060408600fc09d5854181008c00f,
  0x2a9402365410205f403f0274d95060414b01040aa500961504080c800fc0aa5854181031c03e02a8d95,
  0x3a6c12c2a08103c4020813a6c12a2a08103a0a80bf500609b02fca817e10003560208158a810106a8041,
  0xfc0aa5008e9b040820a00fc09d2a08083ec02081])))) (.fork (.fork (.tip (readGen
  [0xa152a3ab0a86] 3 131
  [0x2081506c101070003f02a8e82020c3807e0551b040418500fc09b2a080802a01f81586c101004c005])) (.tip
  (readGen [0xa94283ab0d86] 8 137
  [0xc201f81505410105d0041026ca82020b5007e0552804040c600fc0aa5008080ba01f8150741010088006,
  0x10409d3608083]))) (.fork (.tip (readGen [0x2854a8eac366ca88] 8 136
  [0x365410203e15017ea00c13605f9502fc20003a803f02a8e825854102017404102a940258541020088007,
  0x1f81546c1282a08103fc02081545410107d803f02a8d825854102079804102a9402])) (.tip (readGen
  [0x2c3aa0d84] 9 138
  [0x2001f8158a010107ac03f02b1402020f5007e0562a04041e300fc09d3608081ac01f813a5410102c8006,
  0x1040aa2a08084])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x1d50a0d84] 2 130
  [0x4c01f815474101029004102b0a820203a807e0561d040403201040ac3608080360208154a01010068007,
  0x820541d040410400fc09d3608081])) (.tip (readGen [0x28367552a58b0a88] 6 134
  [0xfc09b2a080826c01f815874d830208f808205528040411a00fc0ac50080819e0208158a8101011800c,
  0xbe02101587410106e803f02b0e82020d0007e0561d2a0c082b401f813a6c101053c03f02b151d0604145,
  0x7e0561d04041f4010409d2a08083]))) (.fork (.tip (readGen [0x283ab0d9b54a8a88] 12 142
  [0x20813a5410103d00410274a820204e80820562a040409a01040ac3a5418100c0004])) (.tip (readGen
  [0x2836b0a84] 4 132
  [0x9201f8158a010107080410274d82020d180820551d040419d01040a83a080833401f8158541010550006,
  0x10409d2a08083])))) (.fork (.fork (.tip (readGen [0xa0eac366ca86] 5 133
  [0x4c01f815854101059803f02a8e8202073007e04d95040408101040aa5008080f801f81546c1010168006,
  0x1040a82a08083])) (.tip (readGen [0x2a3aa0d84] 6 134
  [0x3a05f9b02fc200056803f02a8e825854102051403f02a9402586c102045803f02a0e82586c1020098008,
  0x820562a04041e401040ac3a08083be02081585410106e804102b14023a6c10205956017ea00c1]))) (.fork (.tip
  (readGen [0x283ab0d84] 12 142
  [0xb00c15405f9d02fca817e10001b4020815454101026804102b15023a5410200c0003])) (.tip (readGen
  [0xa8e9d50a0d9b58b0a8a] 10 139
  [0x36a8a830206a807e0551d04040b301040ac5408d950408097010409b2a080811401f813654101014400b,
  0x820562804041da00fc0aa5008083a601f813a6c101060004102b151d060415e00fc0aa3608081c401f01,
  0x4102b15020210380]))))) (.fork (.fork (.fork (.tip (readGen [0x283a7552a58b0d88] 6 134
  [0x40412c00fc0ac54a0181048c03f02a94025874102045803f02b151d060402700fc0ac5074181009800c,
  0x5008082d00208150b0d83020b2807c0561d360c082b4020813654101053c04102b0a82020a2007e0562a,
  0x8204e9b04041df01040ac5408e9b04081db01040ac])) (.tip (readGen [0xa8e9d58b0d9b50a0a8a] 7 135
  [0x5454102033003f027551506040c501040ac500951d040805600fc0ac50080809e020813654101012000d,
  0x5408d95040814901040ac540941d040814100f80aa3a08d95040812e01040ac5454181045c04102b1402,
  0x1040ac5408083ea0208158a811b2a081034401f8154b1403020c9007e04e95040417901080ac]))) (.fork (.tip
  (readGen [0x283ab0a84] 9 138
  [0x1f81546c10105fc04102b0d82020b6007e0551d04040e100fc0a836080817401f8136541010240005])) (.tip
  (readGen [0x2a3aa0d9b58b0a88] 6 134
  [0xfc09b2a080828602081506c101047803f02a0e8202067807e055280404047010409d506c181010800c,
  0x3a0c0833801f813a54101065c041027551b060416e00fc09d3609415040816501040aa3a094150408156,
  0x1f8158a010107d004102b1402020dd007e0542c])))) (.fork (.fork (.tip (readGen
  [0xb0d9b54a8e9d50a0a8a] 5 133
  [0x2b0a820208a807e0551504040e6010409d2a08080fe01f8158a8101016004202a8e8258541020094008,
  0x8204d95040419e00fc0aa50080828402081547410104fc041])) (.tip (readGen [0x283a7562c36a8a88] 8
  136 [0x820562a04a0a820404680840562804a8a820402e80820551d2a0c080920208158a0e83545410200a8015,
  0x5454181033404102b14025454102031803e02a8d9506040b0010409d36080814201f8154b0a830204700,
  0x1040ac54a018105d003f02b1402365410205c404102b1515060412901080ac5009515040812800fc09d,
  0x20d5807e0562804041aa01040ac5408e95040819401040ac5008e95040819300fc0ac5408d95040817d,
  0x840562a0474d8204105008404e9b2a0c083de01f013a6c12a2a08103d201f8154b1403]))) (.fork (.tip
  (readGen [0x2858b0d84] 2 130
  [0x1802081586c101041004102b0e820207f80820551d04040fb01040ac5008081f401f815074101006c007,
  0x7e05615040418c010409b2a08082])) (.tip (readGen [0x2a3a7542836b0a88] 12 142
  [0x4102a9402020fd80820562a04041fa00f809b2a08081e801f8136541010274004])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x1b58b0a84] 9 138
  [0x820551d040414e01040a83a080816202081506c1010198003])) (.tip (readGen [0x2a3aa0d9b58b0a88]
  11 140 [0x5008e95040821200fc09d505418107b804102a941d060415f010409b2a08081e201f81546c1010390005,
  0xfc0aa]))) (.tip (readGen [0x2c50a0d84] 4 132
  [0x20815054101070803f0274d82020b1008205628040415400fc0aa3a080820e02081507410101ac005]))) (.fork
  (.tip (readGen [0x2c36a0a84] 9 138
  [0x410274a820204780820551d040408800fc09b2a08080cc01f8150741010128004])) (.tip (readGen
  [0x2a3a7542836b0a88] 4 132
  [0x860208158a810106c80410274d82020c5807e0561b040411000fc09b2a08080f20208154541010060007,
  0x7e0552804041c601040aa3a08083])))) (.fork (.fork (.tip (readGen [0x1d50a0d9b58b0a88] 6 134
  [0x3654101015404102a8e8202023808205628040404600fc0aa5008e9b040804200fc0ac3a6c181000c00c,
  0x2a0c082ae02081587411b2a081028001f813674a830209180820562a040411a010409d2a08080dc01f81,
  0x208154a012c3a081033801f813aa0d83020b7007e0561d])) (.tip (readGen [0x2836b0a84] 7 136
  [0x9201f815074101051c03f02b1402020a3007e0561d040412e010409b2a080810802081586c1010010007,
  0x8204e9504041ce01040aa3a08082]))) (.fork (.tip (readGen [0xa0e9d58b0d86] 8 137
  [0x900208158a0101031c04102b140202063008204d9504040b001040ac2a080811c01f813a541010124007,
  0x820551d04040cd00fc0ac5408081])) (.tip (readGen [0x2a3a7542836b0a88] 6 134
  [0x58741010468041026d615060411601040aa2a08081d00208158a8101011c03f02a8e82586c102000c00b,
  0x66003f026ca82020c88082055283a0c0828a02081547411b2a08102800208154a012c36081023e02081,
  0xfc0aa50080837401f813a54101]))))) (.fork (.fork (.fork (.tip (readGen [0x7542858b0d86] 6
  135 [0x80020815874101048c04102a8e820208b00820541d040402701040aa50080804c01f813654101000c007,
  0x820561b040415700fc0ac2a08082])) (.tip (readGen [0x283a7552a58b0d88] 6 134
  [0x2096008205528040412601040ac3a08d95040811f01040ac5008d95040804201040ac5074181009800b,
  0x4041a700fc0a8586c181059404102b0e9b060415a00fc0ac2a0808288020813a5410104d804102b1502,
  0x3f0274d82020ef807e05615]))) (.fork (.tip (readGen [0x283a74d84] 2 130
  [0x801f81586c10103fc04102a8e820205e007e0562804040ac01040aa36080814e02081506c1010298007,
  0x7e05615040418600fc09d3608082])) (.tip (readGen [0xa0eaa36b0a86] 7 135
  [0x4b0a82040ae00820551d360c0828e020813a6c101025003e026d515060408c00fc0a8546c181020c008,
  0x10409b2a08083520208154a010105ec03f02b1502020b8007e04e9b])))) (.fork (.fork (.tip (readGen
  [0x2836b0a84] 9 138
  [0x2a8e82020e9007e04e9b04040ba01040ac3a080816401f81507411b2a081012c01f8158a01010198005, 0x41]))
  (.tip (readGen [0x2c50a0e9d54a8d88] 7 136
  [0x3f02a0a82020b780820541b040416900fc09d3608082b601f8154a01010170004]))) (.fork (.tip
  (readGen [0xa8ea836b0a86] 12 141
  [0x84d4017e6c0bf04001fb01040a85874181058404102a9402365410203d003f02b140236541020270005,
  0x3f02b14023a54102])) (.tip (readGen [0xb152a3aa0d86] 8 137
  [0xde02081547410107a404102b1402020f380820562804041e601040ac5408082ba01f81546c1010334007,
  0x820561504041fe00fc0aa2a08083])))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2854a8eac366ca88] 4 132
  [0xbe02081547410101e804102a8a820203c807e05615040406a01040aa3a08080b201f81546c1010060007,
  0x7e0541504041c700fc0a83608081])) (.tip (readGen [0x2a3a7542858b0d88] 6 134
  [0x2fd401826c0bf2a05f840008b007e0562a04040cb01040a85474181009804102a8e823654102000c009,
  0x64404102a9402586c102056803f02a8e825854102050004102b0e8202093007e05528046ca820408fac,
  0x20815854101]))) (.fork (.tip (readGen [0x2a3ab0d9b50a0a88] 11 140
  [0x5d804102b140202078808404d9504040e55405fa80304d8182540c1080009b00fc0a8587418100b8006,
  0x4102a9402365410207e403f02b14023a54102])) (.tip (readGen [0xa8eac36a0a86] 10 139
  [0x8205628040409501040aa50080811401f013aa0a830202f007e05528040405100fc0ac507418100b400a,
  0xfc09b2a08083e4020813a5410106b804102b140202078007e055283a0c081b601f8154a0a830206a80])))) (.fork
  (.fork (.tip (readGen [0xb0d9d50a0a86] 7 135
  [0x7e0551b0474a820402e2a03054017e6c0c12a060840002b007e0551d040404f01040ac3a5418100a4011,
  0x40680082056280474a8204062807c04e9b2a0c0815e01f8158a0e830204200840561d046ca820404000,
  0x507411b2a081028c01f8158a810104dc04102b1402365410204b80410274a8202096807e05528046ca82,
  0x8404d9d2a0c083ba01f813674a83020ee007e04ea82a0c082e601f81587411b2a081028e02081])) (.tip
  (readGen [0xa0d82] 6 135
  [0xb601f815474101056804102a0e82020ab808205628040415600fc0ac2a080828a01f81586c101009c006,
  0x1040ac3a08083]))) (.fork (.tip (readGen [0xa152a3ab0d86] 11 141
  [0x7e0561504040f301040aa2a08081bc01f8154741010364003])) (.tip (readGen [0x2a3aa0d9b58b0a88]
  6 134 [0x40816500fc0aa3a09415040815600fc0ac500951d0408145010409b2a080828601f81506c101047800a,
  0x20fa00820551504041d7010409d36080836e0208154a0101067c03f027551b060416e010409d3609415,
  0x4102b1402]))))) (.fork (.fork (.fork (.tip (readGen [0xb152a3aa0d86] 5 133
  [0x1040aa5874181055403f02a8d8202095807e0562804040c101040aa3a08080d801f813a6c10100ec008,
  0x20815854101073004102a8a82020d9807e0562a0404159])) (.tip (readGen [0x75428366d52a58b0a8a]
  10 139 [0x205980820561d046ca820404b808204d95040404e00fc0aa5008d95040802d010409b3a5418100b0009,
  0x3f02b0e8202103a80304a817e08002bc01f8158a811b2a08101b60208154a010102d004102b1502]))) (.fork (.tip
  (readGen [0xb1428366ca86] 3 131
  [0x1f815054101066403f02b0a8202082807e04e9b04040b700fc0aa3a080816c01f8150741010058005])) (.tip
  (readGen [0xa0e9d54a8d9b58b0a8a] 5 133
  [0x2a8d82020c4808205415040416401040aa3609415040816300fc0aa50080808601f81506c1010104009,
  0x3f026ca82020df007e04e9b04041b900fc0ac50080836c01f8158a0101069003f])))) (.fork (.fork (.tip
  (readGen [0x7542836b0a86] 3 131
  [0xa02081586c101043403f026ca820203b807e05528040407600fc0ac3a0808078020813a541010058008,
  0x3f02a0e82020e0807e04e9b040418700fc0aa3a08083])) (.tip (readGen [0xa0eac36a8a86] 10 139
  [0x3a6c101083403e0274d82545410207b003f02a940202049007e04e95040408a00f80a854541810178005,
  0x2081]))) (.fork (.tip (readGen [0x2c36a8e9d50a0a88] 14 144 [0x500609b0304100027c001]))
  (.tip (readGen [0x2a3ab0d9b50a0a88] 8 136
  [0x5d003f02b14023654102052804102a0d9506040f801040ac500951d040808501040a858541810088008,
  0x41026ca8202101007c04daa2a0c083fc0208154a010107d804102b14023a54102]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [0xa8eac366ca86] 3 131
  [0x1f815054101063403f02b0a820207e00820541b04040b600fc0aa50080802a0208150741010038005])) (.tip
  (readGen [0x2c3a7542836a8a88] 11 140
  [0x109008204e95040420801040aa5008e9b040817600fc0aa3a54181057c03e0274d8254541020360005,
  0x2a03054017e6c0bf2a06084]))) (.tip (readGen [0x1b3a7542858b0a88] 4 132
  [0x8601f81586c101066803f02a8e8202088008205528040410e010409b2a08080400208158741010078006,
  0xfc0ac3608083]))) (.fork (.tip (readGen [0x2a50a0eac366ca88] 9 138
  [0x2b0a8202095007e0541d04040ee01040ac2a08081920208154a011d2a081012c0208154a01010240007,
  0x10409d3608083a201f81505410106b403f])) (.tip (readGen [0x2a3ab0d9b50a0a88] 4 132
  [0x7801f813654101067403f0274a82020c7807e05615040411400fc0aa5008080f201f81507410101e0007,
  0x820551504041c701040ac5008083])))) (.fork (.fork (.tip (readGen [0xb0d9d50a0a86] 10 139
  [0xfc09d2a08081ae020815474101022803f02a8e820202880820562a040404e00fc0aa58a018100b4007,
  0xfc0ac5408d95040815e5405fa802fcd817e540bf08000db])) (.tip (readGen [0x2a3a6d42858b0a88] 9
  138 [0x2b0d82020e9007e0561d040416b00fc0ac50080829c0208158a8101030003f02a9402365410200ac005,
  0x3f]))) (.fork (.tip (readGen [0x2854a8e9d58b0d88] 9 138
  [0xfc0aa3a08081ac01f8158a01010338041026ca8202060007e05515040405001040aa58a018100ac007,
  0x4102b0a820207600820562804040eb])) (.tip (readGen [0x2a3a7542836b0a88] 9 138
  [0x587410104d403f02a8d8202070807e0551d046ca820404b008204d950404089010809b585418100ac008,
  0x3f02b1502020ec807e0552804041d200fc09d3608082fe01f81]))))) (.fork (.fork (.fork (.tip
  (readGen [0x7552a58b0d9b50a0a8a] 11 141
  [0x41026ca82020b000820561d040409b00fc0aa50080805e01f8158a010100b8004])) (.tip (readGen
  [0x283ab0d84] 8 136
  [0x2fca817c18000ba0208158a011d2a0810092a80bf5005f82587410100a804102a0e8236541020014016,
  0x31d5017c6c0bf2a05f8300063007e0561d2a0c0810c01f815074a8302042ac03055017ca00bf3a05f9b,
  0x40815200fc09d365418104bd5017ea00c13605f9502fc20004a004102a962806040c85405f9b02fc100,
  0x7e04e9b04a0a82040e780820551504041aa00fc0a8545418105d004102a8d95060417100fc0aa5008d95,
  0xce01f815474d83020f30082055280474d82040f0807e055280474d82040ef007e04e9b04b0a82040e800,
  0x7e056280474d82040f4807e0551d360c083]))) (.fork (.tip (readGen [0x2c50a0e9d54a8d88] 4 132
  [0x401f813a6c10102f804102b0a820205c00820562804040ae01040aa50080807402081506c10100dc009,
  0x1f81505410106d404102a8d82020b1007e04e9b040410700fc0a83608082])) (.tip (readGen
  [0xb0d9b50a0e9d54a8a8a] 10 139
  [0x5054181026003f02a94023a54102025c03f0274a820204a807e05528040409300fc0ac3a5418100b4008,
  0x1f813a6c101083804102b1402020d7007e04e9504040f000f80aa])))) (.fork (.fork (.tip (readGen
  [0x2c3a7552a50a0d88] 6 134
  [0x2a151d060415600fc09d2a080819e0208154a010101b8041026ce95060404201040ac3a6c181009800a,
  0x7e0562804041df00fc0ac3a54181067003f02a0a82020cb808204e9b040416800fc09d506c1810594041, 0x0]))
  (.tip (readGen [0x1b50a0e9d58b0a88] 11 140
  [0x2b15023a6c102058003f02b14023a6c102057c04102b14023654102036403f02b140236541020360005,
  0x1f81546c10105e003f]))) (.fork (.tip (readGen [0x2c36a152a3a74a88] 11 140
  [0xfc0aa2a08081e2020813654101039004102a8e8250541020360003])) (.tip (readGen
  [0x2c3a7552a50a0d88] 11 140
  [0x5054101083d6017ea00c13a06095030420007b803f02b14023a54102058004102a94023a6c1020364004,
  0x1f81])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x283ab0d84] 4 132
  [0xd401f813a54101014804102a94020201b80840561d040402000fc09b2a080803c01f813a6c101004800a,
  0xfc0ac50080824201f8158a8101040c03f02a8e820207f008205615040407a01040aa3a08080])) (.tip
  (readGen [0x2a3a6d42858b0a88] 6 134
  [0x1040aa5008d95040811601040aa3a08d95040802701040a83a08d95040802600fc0aa5074181000c00b,
  0x2b0d95060415a01040ac3a080829e02081547412c36081028aa80c12a05f820008f808205628040411e,
  0xfc0ac36080837402081586c1010680041]))) (.fork (.tip (readGen [0xb0d9b54a8e9d50a0a8a] 13 143
  [0x820562a04040f554060a802fcd817e540bf080009e01040ac5408e95040806200fc0aa587418100c4004, 0x0]))
  (.tip (readGen [0xa8ea836b0a86] 5 133
  [0x2a9402020cf00820541d040419b010409d2a080832c01f815854101056404102a0e82586c102000800a,
  0x2081546c10107cc04102b1402020ea80820551504041cc01040ac500808372020813a6c101069003f])))) (.fork
  (.fork (.tip (readGen [0x283ab0d84] 9 138
  [0x3f0274d82020f5007e05515040417501040aa500808192020813a541010128004])) (.tip (readGen
  [0x2a3aa0d84] 9 138
  [0x820562804041e801040ac3a08083c601f815854101053004102a9402586c10200ac004]))) (.fork (.tip
  (readGen [0xb0d9d50a0a86] 13 143 [0x820551d04040f55005f9b02fc10000c4002])) (.tip
  (readGen [0xb0e9d50a0d86] 8 137
  [0xce0208158a8101078804102a9402020ef00820561504041d000fc09d2a0808260020813a6c101031c006,
  0x1040aa3a08083]))))) (.fork (.fork (.fork (.tip (readGen [0x7552a50a0d9b58b0a8a] 5 133
  [0x3601f8158a0101046403f0274a8202036808204d95040405301040aa50080808a020813a6c1010104007,
  0x820541d04041b900fc0ac3a08083])) (.tip (readGen [0x2a3ab0d84] 6 134
  [0x2a0a82020a1808204d95040411e01040ac2a08081ce01f8154a0101032c03f02b14025474102009c008,
  0x7e0541d040416801040ac506c181056804102a8e82506c102055803f]))) (.fork (.tip (readGen
  [0x2c50a152a3a74d88] 4 132
  [0x1f815054101075004102a8e82020b100820541b04040fe00fc0ac2a08081be01f81546c10102f8005])) (.tip
  (readGen [0xb0da83a74a86] 5 133
  [0x4c01f813654101062404102a0a82020b3007e05415040412200fc0ac5008080fa01f81505410101ec009,
  0x1f813a6c101075803f02a8e82020e4007e0551504041be00fc0ac5008083])))) (.fork (.fork (.tip
  (readGen [0x2c366d4283a74a88] 6 134
  [0x8205515040414400fc0a83a54181050003f02b0a8202096008205628040407e00fc09d5854181009c008,
  0x8204e9b04041cb00fc0aa3608082f4020813a6ca83020a280])) (.tip (readGen [0x283a7552a36b0a88] 9
  138 [0x5a01f8154a010105fc03f02b1402020bf007e0561b040416b00fc09d36080829801f81546c10102e8007,
  0x8204e9b040420300fc09b2a08083]))) (.fork (.tip (readGen [0x2a3a7542858b0d88] 4 132
  [0x60208158a810103f804102b0d8202055808205615040407900fc0ac5408080d401f8154741010080008,
  0x3f02a94020209e008204d95040411001040ac3a08082])) (.tip (readGen [0x2836b152a3a74a88] 8 136
  [0x2b14025474102073c03f02b14023a6c102060803f02b14025454102052804102a8d82505410203a8007,
  0x820551504042025405fa80304d817e540bf08001fe01040a85854181079803f]))))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1b3a7542858b0a88] 7 136
  [0x1f815474101048004102b0e8202057807e0561b0404080010409b2a080805201f8150741010010005])) (.tip
  (readGen [0xa8ea836b0a86] 10 139
  [0xe020815054101080404102b1402020e9807e04d9504040f000fc0aa3608081c601f8136541010254006,
  0x1040aa5008084]))) (.tip (readGen [0xa0eaa58b0d86] 5 133
  [0xfc0ac2a08080fe01f8158a810101ec03f02a94020201c807e0562a3a0c0804a020813654101007c00a,
  0x1040ac5408082cc01f8158a81283608102c601f8158a8101048803f02b0e820208a808204e9b040410b]))) (.fork
  (.tip (readGen [0xa94283ab0a86] 8 137
  [0xfa02081586c10105480410274d82020a400820541d04040f800fc0aa50080817201f8136541010234006,
  0x1040a83608082])) (.tip (readGen [0x2836b0a84] 2 130
  [0x18020813a6c101061804102a8e82020c2007e0561b040410c00fc0a82a080816a01f81507410101d4007,
  0x820562804041af010409b2a08083])))) (.fork (.fork (.tip (readGen [0x283aa8d9b58b0a88] 6 134
  [0x5454101016c0410274d8202023808205628040404400fc0a8546c181010803f02b0e82546c102000c00a,
  0x7e04d9504041bf00fc0aa50080836e01f8158a8101069403f026d515060412300fc0aa36080818601f81, 0x0]))
  (.tip (readGen [0xa8eac36a0a86] 7 135
  [0x2a081028c01f01506ca830206100820562804a8e8204042008205528040404f01040ac5054181008400c,
  0x8204e9b2a0c082de01f013aa0a83020b4808404da82a0c082b601f8158a011b2a081029201f81547411b,
  0xfc0ac5008083ea020813a5410106a0041026ca82020d080]))) (.fork (.tip (readGen [0xa0e9b58b0a86]
  7 135 [0x7ea80c13a0609b0304200031004102a8d95060405c00fc0a83a08d95040802801040ac5074181001000c,
  0x5008082a001f815874d83020a3807e0541d360c0828c01f8158a011d36081025c01f81365410104b5601,
  0x8204e9b2a0c083b80208136a0a83020b980820551b040417000fc0aa])) (.tip (readGen
  [0x7542836b0a86] 5 133
  [0x50741010710041026ca820209f807e0561d0404045010409b5854181009404102a9402586c1020008007,
  0x7e04e9504041ca01040aa3a080838a01f81]))))) (.fork (.fork (.fork (.tip (readGen
  [0x2a3a7542858b0d88] 9 138
  [0x7e0562a04040ce01040ac3a0808194020815854101022550182a00c13606095030420000ac004])) (.tip
  (readGen [0x283ab0d84] 7 136
  [0x8a02081365410102bc04102b0a8202046007e04e95040405600f80ac3a080805202081507410100a000a,
  0xfc09d3608083ba01f8158a8101049c03f02a94020209200820551d04040cc00fc0ac5008081]))) (.fork (.tip
  (readGen [0x2a3aa0d84] 2 130
  [0xf601f81546c10102f003f02b140202055007e04e9b04040a701040aa50080814801f8150741010068007,
  0x7e05615040418400fc0ac3608081])) (.tip (readGen [0xa0e9d36b0a86] 5 133
  [0x546c101069003f02b1402020c4807e0542c2a0c082c6020813a6c12c2a08102aa01f81506c1010204007,
  0x7e0551d04041f3010409b2a080834c01f81])))) (.fork (.fork (.tip (readGen [0xb0a82] 1 129
  [0x2081506c101060c03f02b0d8202038807e0541d040406700fc0aa3a08080c80208136541010030005])) (.tip
  (readGen [0xb14283a74d86] 6 135
  [0x3f02a0a82020b700820541b040416700fc0aa3608082ca020813a6c1010558004]))) (.fork (.tip
  (readGen [0x2854a8e9d36b0a88] 11 140
  [0xfc0a8546c18107e4041026d41506040f300fc0aa3608081ca01f8158a01010390004])) (.tip (readGen
  [0xa962c3aa0d86] 10 139
  [0x5854101083803f02b1402020f6807e04e9504040b4010409d365418100b403f02a94023a6c10200b0005,
  0x2081])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x2854a8e9b58b0a88] 4 132
  [0x640208158a0101046c04102b150202088008204d95040406a01040aa3a080807e01f8154741010078007,
  0x7e0541b04041d400fc0aa3608083])) (.tip (readGen [0xa0d9b58b0e9d54a8a8a] 13 143
  [0x1f813a5410107f004102a94023a6c1020188002]))) (.tip (readGen [0x2858b0d84] 4 132
  [0x2081586c101055003f02b0a820209f00820561d040412101040aa3a080822801f8150741010080005]))) (.fork
  (.tip (readGen [0x283ab0d9b54a8a88] 11 140
  [0x840552c2a0c081b00208154a011d2a0810136a80bf5005f9b02fca817e10001320208158a81010180009,
  0x5408e9b040821200fc09d365418107e403f02a96280604176010409d2a08081e401f815874a830206e00,
  0x1040ac])) (.tip (readGen [0x2c36a8e9d50a0a88] 9 138
  [0x9c0208158a8101022404102a940202044008205628040405000fc0aa3a080809a01f815474101012800c,
  0x4041f1010409b2a08083b2020813a5410106b004102a9402020ca80820551504040eb00fc0aa2a08081,
  0x3f02b1502020fb808204d95])))) (.fork (.fork (.tip (readGen [0x2c367552a50a0a88] 6 134
  [0x1040a83a080828601f8158a010104d803f026ca82020678082055280404055010809d36541810108007,
  0x7c0561d046ca82040ce008204e950404168])) (.tip (readGen [0x283a6d52a58b0a88] 9 138
  [0x40413501040ac5408d9504080d4010409b2a08081940208158a810102c403f02b0e82365410200ac008,
  0x1040ac3608082fe01f8158a810105b003f02a9402020b5808204e9b]))) (.fork (.tip (readGen
  [0x1d50a0d9b58b0a88] 9 138
  [0x3674a830206a007e0562804040b201080ac3a08d95040809601040a83a08080cc01f8136541010134008,
  0x4102a8e82020ec808204e9b040416c01040ac54080826a01f01])) (.tip (readGen [0x2a3aa0d9b58b0a88]
  11 140 [0x50080841001f813aa0a83020f7007e04d9d2a0c082ec01f81546c101039003f02a0e82365410200b8005,
  0x1040aa]))))) (.fork (.fork (.fork (.tip (readGen [0x2c3a7552a50a0d88] 4 132
  [0xe02081507410102f803f0274a820201e807e04e9b040403701040ac2a080802e0208154a01010048007,
  0x7e05628040410a01040a83a08082])) (.tip (readGen [0x7552a50a0d9b58b0a8a] 10 139
  [0x54a011d2a08103d8020815074101074c04102a940202059807e04d9d2a0c080bc0208136541010130006,
  0xfc0a83a080840a01f81]))) (.fork (.tip (readGen [0x1d50a0d9b58b0a88] 11 140
  [0x82004102a94023a5410207b9401826c0c1040015f010409b3a54181036004102a9402365410200b8005,
  0x1f815474101])) (.tip (readGen [0x2836a8e9d58b0a88] 6 134
  [0xfc0ac50080833e02081365410104e403f02b151b060411f01040aa3a080808c01f813a6c1010110009,
  0xfc0ac5408083e801f815454101079004102b1502020dd007e0562a04041a0])))) (.fork (.fork (.tip
  (readGen [0xa0e9b58b0a86] 3 131
  [0x2201f815874101043403f026ca8202080007e055280404074010409d36080807801f815474101004c007,
  0x820541b04041b400fc0ac5008082])) (.tip (readGen [0xb0da83a74a86] 8 137
  [0x1f813a6c101073c03f02a8d82020c1007e05515040417400fc09d2a080810a01f8150541010174005]))) (.fork
  (.tip (readGen [0x2854a8eac366ca88] 12 142
  [0xfc0aa2a08081e801f81547412c2a08101b401f8154541010274003])) (.tip (readGen
  [0x2854a8e9d36b0a88] 6 134
  [0x7e04d9504041f800fc0aa3608083e80208158a012a3a08102dc01f81506c10103d8004]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xa94283ab0d86] 3 131
  [0xe801f8154a010100d80410274d8202019808205528040401d00fc0ac3a080803801f8158541010038008,
  0x4102b14020208080820541b04040ad010409b2a08080])) (.tip (readGen [0xa0d9b58b0e9d54a8a8a] 10
  139 [0x3f02a940202106807e04e950404205010409d2a08083a6020813a6c1010248004]))) (.tip
  (readGen [0x2a58b0e9d50a0d88] 6 134
  [0x54a012c3a08102b40208158a8e83020ab808204e9b0404126010409d2a080823401f8158a810101b8009,
  0x208154a0101077c04102b152806041db00fc0ac2a08083300208158a811d3608102ce01f81]))) (.fork (.tip
  (readGen [0xa0eac366ca86] 7 135
  [0x1040aa5008d95040808300fc0aa3609615040805c010409d585418100a404102a0e82585410200a000e,
  0x60414701040ac2a080825a01f81547410103a550182a00bf36060950304200023004102a0e950604084,
  0x7e04e9b04b0a82040ee008204e9b04a0a82040e7007e0551504041a900fc0ac505418105cc03f0274d95,
  0x8204e9b04b0a82040ee80])) (.tip (readGen [0xa0eaa36b0a86] 5 133
  [0x8a0208154a010106d8041026ca820203f808205515040405a01040ac54080808601f81586c101007c006,
  0xfc09d3608083])))) (.fork (.fork (.tip (readGen [0x7552a58b0d9b50a0a8a] 10 139
  [0x5874102025c03f02a940202027008205628040404c5006095030410000b403f02a94023a5410200b0008,
  0x4102b0e820207800820562a500c081b601f81365410102d003f02a9402])) (.tip (readGen
  [0x2a3a7542836b0a88] 9 138
  [0xfc0ac5408083e201f8154a0101053003f02b0e820209a007e04d95040408900fc09b585418100ac007,
  0x410274a82021060082055150404200]))) (.fork (.tip (readGen [0xa152a3ab0d86] 7 135
  [0x8210001980208154a011b2a081018401f815474d830202e007e05515040404f00fc0aa58a0181008400c,
  0x7e0562a360c082b801f8150a8d83020ad80820551d040412d01040ac2a08081d2a80c15005f9b0304a81,
  0x208158a012a3608103ca020813aa8d83020ee807e0551d04a0a82040b980])) (.tip (readGen
  [0xa0dac3a74a86] 7 135
  [0x2a081011801f013a6ca830204200820541d2a0c0810001f81585410101bc03f02b0d823a54102001000b,
  0xb8a00c13a05f9b02fca817e100039c01f8158a011d3608102e60208158a011d2a081028c020813a6c128,
  0x20815454101082404102a8e82020fe807e0542c2a0c083]))))) (.fork (.fork (.fork (.tip (readGen
  [0x2a3a7542858b0d88] 10 140 [0x7e0562a04040d501040ac2a080812e02081587410100b0003])) (.tip
  (readGen [0x2854a8e9d58b0d88] 6 134
  [0x2096007e0562a046ca820408f80820552c500c0822c01f8158a0101032c04102b150250741020098009,
  0x2081585410107e003f02a8d82020f200820562a360c082b402081545410104e403f02a8e82]))) (.fork (.tip
  (readGen [0xa8e9d50a0d86] 5 133
  [0x8a0208154a0101056404102b0d820208a807e0561d040410b01040ac5408081820208158a810101c0006,
  0x1040ac2a08083])) (.tip (readGen [0x283ab0d9b54a8a88] 9 138
  [0x5802081365410105fc04102b0a8202065007e05528040409101040aa2a0808120020813a541010224009,
  0x1f813a6c101083003f0274a82020fb807e0552804041ad00fc0ac5408083])))) (.fork (.fork (.tip
  (readGen [0xb0e9d50a0d86] 5 133
  [0xfc0aa3a08080e001f8154a010101b403f02b140202036007e04e95040404501040ac3a6c1810094008,
  0x20815054101075803f0274a82020dc008204e9b0404166])) (.tip (readGen [0x6d4283a7552a58b0a8a]
  10 139 [0xda0208154a011d3608102bc020813a6c10102d003f02b14023654102017803f02a9402365410200b0006,
  0x7e0561b040417700fc0ac5408082]))) (.fork (.tip (readGen [0xa152a3ab0d86] 10 139
  [0x8204eaa360c083d801f81505410103b4041026ca8202071008205515040408a01040a854741810178005, 0x0]))
  (.tip (readGen [0xb0e9d50a0d86] 10 139
  [0x3055017e740bf2a05f84000f6007e0562a0474a82040af007e04e9b2a0c081b601f813a6c101035c007,
  0x1040aa2a0808422020815454101083404102a9402020f6ac])))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x7542858b0d86] 3 131
  [0x1a01f81586c101042003f02a8e820207e808205615040407700fc0ac3a080803a01f8154a01010070007,
  0x7e0541d040411300fc09b2a08082])) (.tip (readGen [0x6d42854a8e9d58b0a8a] 5 133
  [0xe601f81546c10106cc041026ca8202095807e0562a040411d00fc0ac5008082380208154741010100006,
  0x1040ac3608083]))) (.fork (.tip (readGen [0x2a3ab0d9b50a0a88] 12 142
  [0x8204d9504041fb01040aa50080813a0208158a01010270003])) (.tip (readGen [0x1d54a942836b0a88]
  6 134 [0x3654102050004102a0e82586c102047c04102b0e8202067808204e9b040408200f809b5854181009800b,
  0x7e540bf080019c01040a83a09615040815a00fc0aa5009615040815701040a85474181051404102a9402,
  0x3f02a0e82020dd00820541d04041a0540609d0304d81])))) (.fork (.fork (.tip (readGen
  [0xa0eac54a8d86] 7 135
  [0x4062ac02fd50182740c136061150304280017003f02b0e82546c10200a403f02a0e82546c10200a000d,
  0x545410105c004102b15023a6c102057003f02a94023a6c102056c03f02a8d8202096807e0562804a8d82,
  0x4081e500fc0aa3a6c181077404202a8e9b06041dc01040a82a080830202081546c1282a08102e602081,
  0xfc0ac5008e9b])) (.tip (readGen [0xa8eac50a0d86] 8 137
  [0x4102a9402020f300820541d04041e100fc0a82a080829401f81506c1010088004]))) (.fork (.tip
  (readGen [0xb0d9d50a0a86] 11 141
  [0x4102a8e820206f00820562a04040dc00fc09d2a08081b20208158a810100bc004])) (.tip (readGen
  [0x2c3aa0d84] 7 136
  [0xc001f8158a0101077403f02b1402020ee00820561504041ce00fc09d2a080825c020813a6c1010314007,
  0x820551d04041e501040ac5408083]))))) (.fork (.fork (.fork (.tip (readGen
  [0x283a7562c54a8d88] 6 134
  [0x40412c01040ac500951b040812300fc0ac5008080b601f815454101011004102b0e82546c102009c00a,
  0x79003f02a8e9b06041db00fc0ac2a08082f401f8158a012a3608102ce0208158a9403020b280820551b,
  0x20813a6c101])) (.tip (readGen [0x283a74d84] 4 132
  [0x20815854101062003f02b1402020b1007e04e9b040415401040aa36080815c01f81586c10100e0005]))) (.fork
  (.tip (readGen [0x283a74d9b58b0a88] 11 140
  [0x7e04daa2a0c082ec020815074d83020af807e0551d04040e4010409b50541810360004])) (.tip (readGen
  [0x2c36a0a84] 4 132
  [0x1f81365410107080410274a82020de80820551d04041bc00fc0ac50080827c01f8150741010148005])))) (.fork
  (.fork (.tip (readGen [0x283ab0d84] 6 134
  [0x2a0a820203f007e04e9b040406e00fc0aa3608080b6020813a54101015404102b0e823654102000c008,
  0x7e0551504041bf01040ac5008082580208158a8101049803f])) (.tip (readGen [0x283a7552a36b0a88] 8
  136 [0x506c18102e404102a961b06040b0010409b54541810238041026d415060408d00fc09b3a54181021c00d,
  0x40d5aa0304a817e08002fa0208158a010105f00410274d825854102057403f026d61506040c800fc0aa,
  0x10409d365418108280410274d8202101007e0562a0474d82040f7807e05528046ca82]))) (.fork (.tip
  (readGen [0xa8ea858b0d86] 3 131
  [0xc020815874101040403f02a94020207e807e0562804040fc00fc0a83a080803801f8158a81010044009,
  0x1f815854101063403f02b0d820209d008204d95040410f01040ac3608082])) (.tip (readGen
  [0xa8ea836b0a86] 13 143 [0x1f8158a010107f004102a940236541020278002])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x2a50a0e84] 2 130
  [0x2081506c101029c04102a9402020530082056150404068010409d36080803402081586c101002c005])) (.tip
  (readGen [0x2a3a7542836b0a88] 11 140
  [0x30410007e403f026d51506040f300fc09b2a08081e401f8154a0101039403f02a94023654102026c006,
  0x7e0562a04042085005f95]))) (.tip (readGen [0xa8eac50a0d86] 5 133
  [0xaa02081505410106e40410274d82020b2007e05628040415900fc0aa5008080e001f81507410101b4006,
  0x1040a82a08083]))) (.fork (.tip (readGen [0x2a3ab0d9b50a0a88] 9 138
  [0x2c020813a54101024403f02a940202044807e05628040408800fc0ac5408080a001f815874101012c008,
  0x20813654101074804102a8a82020760082055283a0c081])) (.tip (readGen [0x283ab0a84] 4 132
  [0x1602081506c101062003f026ca820203d007e04d95040405900fc0ac36080807e02081586c1010078007,
  0x7e04e9b04041c300fc0aa3608083])))) (.fork (.fork (.tip (readGen [0xa8e9d50a0d9b58b0a8a] 7
  135 [0x604080010409d3609515040805c00fc0aa3a08d95040805600fc09b2a080809e01f8158a01010120013,
  0x6040c401040a8546c1810308041027551b06040af010409d2a08081400208158a8101025003f02a961d,
  0x56c03f02a941d060414600fc0ac546c181048004102a151d06040d0010409b54541810330041027551b,
  0x54541810774042027551506041dc01040ac5408d95040819201040aa5008e9b040816f00fc0a85454181, 0xfc09d]))
  (.tip (readGen [0x7542836b0a86] 8 137
  [0x1040aa3a08082960208154a0101052003f02b0e8202098008204d950404086010409b585418100a8006,
  0x8204e9504041d0]))) (.fork (.tip (readGen [0x283ab0d84] 9 138
  [0x3605f9502fc200035004102a8e8202067007e0562a04040ca01040ac2a080812001f813a541010134005,
  0x15017ea00bf])) (.tip (readGen [0xb0d9b50a152a3a74a8a] 5 133
  [0x9801f8158a0101072003f02a8a82020a1008205615040412b00fc0a82a08081cc01f81547410101f4007,
  0x8204d9504041f301040aa3608083]))))) (.fork (.fork (.fork (.tip (readGen [0x2858b0d84] 7 136
  [0x8a01f815854101021004102a0e8202014807e05628040402801040aa3a080804201f8136541010010006,
  0x1040ac3a08081])) (.tip (readGen [0xa0eaa58b0d86] 8 137
  [0xa6020813a5410104e004102a94020209480820562a040412801040ac54080818e020815874101008c008,
  0x3f0274d82020f1007e0561504041ab010409b2a08082]))) (.fork (.tip (readGen [0xa0e9d54a8d86] 3
  131 [0x1401f81546c10104ec03f0274d8202083007e0561b040410100fc0ac50080815a01f8154a010102a0006,
  0xfc0ac2a08083])) (.tip (readGen [0xb0d9b50a0e9d54a8a8a] 7 135
  [0x3654181052403f02a961506040c501040aa3a54181021004102a0d95060408300fc09d5854181008400b,
  0x2a08103c0020813a6c12a2a081039c01f8154a010106a403f02b1402020d4008204d95040417b00fc09d,
  0xfc09d2a08083ea020813a6c12c])))) (.fork (.fork (.tip (readGen [0x283ab0a84] 2 130
  [0xc01f813a6c10101d403f02b0d820203980820551d040406901040aa5008080d001f8136541010050006,
  0x1040a83608083])) (.tip (readGen [0x283ab0d84] 7 136
  [0xb801f81505410105cc04102a9402020b4808204d9504040c400fc0aa3608080b802081507410100a0006,
  0xfc09d3608083]))) (.fork (.tip (readGen [0xa8eac366ca86] 7 135
  [0x40816901040a83609615040815b00fc09b2a08081ee0208154a010103a403f02a8e82585410200a0006,
  0x7e0541504041f500fc0a83a09615])) (.tip (readGen [0x2c54a8e9d50a0d88] 9 138
  [0x20815854101080003f02a8a82020f880820551d04041eb00fc0aa5008083d001f81546c1010338005])))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0xb0e9d54a9428366ca8a] 5 133
  [0x2a0a82020cb00820541d04040e0010409d3608080f801f81585410101b403f02b0d823a541020008007,
  0xfc0aa50080839401f813a54101066c03f])) (.tip (readGen [0xa8ea858b0d86] 8 137
  [0x1040ac3a08082520208158a0101046003f02b0e82020640084055283a0c0805401f8154a0101008c007,
  0x4102b0a82020ca00820561b040415d]))) (.fork (.tip (readGen [0xb0d9b54a8e9d50a0a8a] 11 141
  [0x1f81545410103cc04102b15020206f00820561d04040dc00fc09d2a080813202081587410100bc005])) (.tip
  (readGen [0xa0d9b58b0e9d54a8a8a] 7 135
  [0x20ad807e04e9b04a0a8204092007e0541d2a0c081a002081506c11d2a081018401f8154a0101028000d,
  0x7e04e9b04041a800fc09d2a080834201f813a6c12a2a08102e6020813a6c1282a08102d201f813aa0a83,
  0x3f02b1402021048082056282a0c083c001f8154a0a83020ee00820562804a8a82040e700])))) (.fork (.fork
  (.tip (readGen [0x2c367552a50a0a88] 9 138
  [0x274a8202064807e0552804b0e820404b008205528040404d01040ac5008080960208158a01010090009,
  0x7e0541d0404195010409b2a080826201f813a5410104a804102a94023a541020350041])) (.tip (readGen
  [0x1d50a0d84] 7 136
  [0x20815874101077403f02a8e82020ae007e05528040415800fc0ac2a080828e02081586c10100a4005]))) (.fork
  (.tip (readGen [0x283ab0d84] 11 140
  [0x2a08101b8a80c1500609b0304a818210001b2b00bf5405f9d0304a817e10001b001f8154541010180006,
  0x7e04e9b04a8a820410900820542a2a0c082ec0208158a811d])) (.tip (readGen
  [0xa0d9b58b152a3a74a8a] 7 135
  [0x2b14025454102052403f02a8d825054102033004102a0d82545410203080420274d825054102017000e,
  0x60403e027551b0604173010409d3609515040816f01040ac5409415040815c00fc0aa5054181056c041,
  0x2b141506041e500fc0aa3a0941504081dd01040ac500951d04081ce00fc0aa2a0808342020813a6c101,
  0x208158a010107f403f]))))) (.fork (.fork (.fork (.tip (readGen [0xa94283ab0d86] 5 133
  [0x40405300fc09b2a080808201f8158a010100e403f02a94025874102009403f02b0e8236541020008009,
  0x7e0541d040413d00fc0ac50080824a01f8154a0101048804102b0a820203e007e04e95])) (.tip (readGen
  [0x2a58b0d9d50a0a88] 8 136
  [0x2a94023654102034804102b15023a54102031803f02b15025074102021404102b15023a54102017400e,
  0x2a9402365410204c804202b1502365410204c004102b1502365410204bc03e02b15023654102034c041,
  0x3a08d9504081cd00f809d3654181054c03e02b0e823654102052d5017ea00c13605f9502fc20004e003f,
  0x1f81587410107d8042026ce9506041e200f80ac]))) (.fork (.tip (readGen [0x2c50a0e9d366ca88] 4
  132 [0x1f815054101068c04102b0a82020b100820551d04040df01040aa36080817002081506c1010164005]))
  (.tip (readGen [0xa0e9d54a8d9b58b0a8a] 7 135
  [0x2a0c082d202081506c101054004102b14023a6c102052403f02a941b06040c400fc0aa5054181017000a,
  0x7e055150404181010409b545418105cc03f02a9402020b82c02fd5017e740c12a05f84000b7808204da8,
  0x3f026ca82020d400])))) (.fork (.fork (.tip (readGen [0x2c366ce9d50a0a88] 4 132
  [0x7c020813a5410101e804102a8e820203c808205528040407800fc0ac3a08080a40208158541010080007,
  0x7e04d95040419a00fc0a83a08082])) (.tip (readGen [0x283a7552a36b0a88] 11 140
  [0x20bc008205628046ca82040bb00820561d360c082c001f813a6c101039403f02a940236541020264006,
  0x3f02a94023a6c10207e404102b1502]))) (.fork (.tip (readGen [0x2a3ab0a84] 8 136
  [0x5a950182540bf04000f800fc0aa5008d9504080ea00fc09b5854181008804102a8e82586c1020014007,
  0x1f81506c101080804102a0d82545410207f803f02a0e82586c102])) (.tip (readGen
  [0xb0d9b54a8e9d50a0a8a] 10 139
  [0x41026ca8202103808204d95040420601040aa50080812a0208158a81010228004]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [0x283ab0d84] 2 130
  [0xe6020813a6c10100c803f02b0e820200d808205615040401401040aa3a08080200208154a0101002c008,
  0x4102b14020207f80820541b04040ac010409b2a08080])) (.tip (readGen [0xa0d9b58b0e9d54a8a8a] 12
  141 [0x304e8182540c1080021301040ac5008e9504081fb00f80a83a54181058404102a94023a6c1020268004,
  0x5805fa8]))) (.tip (readGen [0x2a3a6d42858b0a88] 4 132
  [0x3a0208158a8101046c03f026ca820208a007e0561d040411201040aa50080822001f8150741010438008,
  0x3f02b0d82020e300820561b04041b100fc0ac3608083]))) (.fork (.tip (readGen [0xb0da83a74a86] 10
  139 [0x3a6c1282a08103d801f81547410103b403f026ca820205d807e05515040409200fc0aa50541810178005,
  0x1f81])) (.tip (readGen [0xb0d9b50a0e9d54a8a8a] 5 133
  [0x2c01f813a54101064003f02b0a8202092807e05528040407f00fc0aa2a08080fa01f81505410101f0008,
  0x4102b1402020df007e04d9504041a400fc09d3608083])))) (.fork (.fork (.tip (readGen
  [0x2c36a8e9d50a0a88] 8 136
  [0x60408700fc0aa5874181021803e0275515060405d01040ac500951d040804900fc0ac5454181008c013,
  0x2a8e82365410204bc04102b14025454102033403f027551506040c601080aa365418102fc03f02a9628,
  0x36060950304200064c04102b15023654102052c04102a94023654102052803f02a8e82365410204c003f,
  0xde0208136a8a83020f3807e04daa2a0c083cc01f8154a011b2a08103b0020813a5410106a950182a00bf,
  0x1040ac5408083ec01f8158a011b2a08103])) (.tip (readGen [0x6d4283a7552a58b0a8a] 7 135
  [0x408b807e04e9b04040d100fc0ac5408d9504080c501040ac54a018102bc03f02b0e823654102008400c,
  0x20a4807e05528046ca8204093807e05628046ca8204092007e0552804b0e8204090007e0561d046ca82,
  0x2081586c10105ed5017e540c1040015100fc0ac5008082a001f815874d83]))) (.fork (.tip (readGen
  [0x7552a50a0d9b58b0a8a] 7 135
  [0x8404d9d2a0c0824801f8158a010103456017ea80bf36060950304200034004102a94023654102015800e,
  0x56003f02b14023a6c10205440410274d82020a8007e0552804b0e82040a3807c0561d046ca82040a080,
  0xba01f8158a0e83020d100820541d04041a1010409d506c18105bc04102a0e95060415b01040ac3a54181,
  0x208154a011d2a08103])) (.tip (readGen [0x28366d62c3a74a88] 9 138
  [0x1f815454101082c03f02a8e82020ff80820541504041ea00fc09d36080811e020813a541010198005]))))) (.fork
  (.fork (.fork (.tip (readGen [0x2a58b0d9d50a0a88] 12 142
  [0xfc0ac5408081ba0208158a811d2a08101b402081587410102755017ea00c13606095030420000c0004])) (.tip
  (readGen [0x1d50a0d9b58b0a88] 9 138
  [0xe0020813a5410107a803f02a940202099808204e9b04040b101040a83a08080cc01f8136541010128006,
  0xfc0aa3a08083]))) (.fork (.tip (readGen [0xa0e9b58b0a86] 8 137
  [0x2a8e820205f80820561b04040b901040ac50080816002101587411b2a08100540208150741010014008,
  0x820562a040415300fc09d3608081a6020813654101031c03f])) (.tip (readGen [0xa0d9b58b0a86] 3 131
  [0x7601f813a6c10106d003f02a8e82020d8007e05628040419900fc0a82a080820a01f81507410100f0007,
  0x7e0562804041c100fc09b2a08083])))) (.fork (.fork (.tip (readGen [0x2c3aa0d84] 8 136
  [0x2050807e0561d2a0c080ca0208158a011d3608100ba021013a6ca83020248082056283a6c20100a800e,
  0x5008e9504080d301040ac5408e9504080d201040ac5408e9b04080c800fc09b3a5418102c003f02a8a82,
  0x1040ac54a0181077803f02b151d060415d01040ac5408e9b040812901040ac5008e9b040812800fc0ac,
  0x5805fa80304e817e6c0bf08001e9])) (.tip (readGen [0xa0e9d54a8d9b58b0a8a] 8 137
  [0x1f815454101060803f026ca82020ba007e05528040417101040a83608082d4020813a6c1010528005]))) (.fork
  (.tip (readGen [0x2854a8eac366ca88] 11 140
  [0x305401826c0c12a060840007980820551504040f201040aa3a0961504080d801040a85454181026c005,
  0x1f81546ca83020fcaa])) (.tip (readGen [0x2836a8e9d58b0a88] 9 138
  [0xe201f8158a010107c003f02b1502020a6007e0551b04040c000fc0aa3a08081640208136541010140008,
  0x410274a820210800820562a040420400fc0ac5008083])))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x283a6d52a58b0a88] 6 134
  [0x5874102047c03f0274d820208d007e0561d046ca820408b007e0562a04040c300fc0aa58a01810108009,
  0x7e0561b04041a501040aa50080829e01f813654101049803f02b15023654102048c03f02a9402])) (.tip
  (readGen [0x2a3a6d42858b0a88] 7 136
  [0x44020815874101054403f02a940202090008204d95040411700fc0ac50080818401f8154741010010006,
  0x1040ac3608083]))) (.fork (.tip (readGen [0x2c36a8e9d50a0a88] 15 146 [])) (.tip
  (readGen [0xa8e9d50a0d9b58b0a8a] 7 135
  [0x500951d040812e010809b54541810330042027551b06040c401040ac54080812801f813654101013c00e,
  0x5c004102a94023a6c10205bc03f02b1515060415c00fc0aa5874181051c03f02a941d060414600fc0ac,
  0x1040ac500951504081e5010409d54541810774041027551506041dc01040aa500808342020813a6c101])))) (.fork
  (.fork (.tip (readGen [0x283a7562c36a8a88] 11 140
  [0x3f026ca82020bc00820562a0474a820404d807e0552c500c081320208158a01010180004])) (.tip
  (readGen [0x1d50a0d9b58b0a88] 12 142
  [0x1f81547410107e803f02a9402020b0807e04d9504040dd00fc09b3a541810368004]))) (.fork (.tip
  (readGen [0xb142854a8e9d366ca8a] 5 133
  [0x7e0541504041f300fc0aa3a09615040816301040a83608081cc02081546c1010380004])) (.tip (readGen
  [0xa962c3aa0d86] 7 135
  [0x3a6c181045c0410274a8202068807e0562a0474d8204062807e0562a040406f00fc0ac3a6c181008400d,
  0x5008e9b040816900fc0aa500961d040815c01040aa5008e9b040812701040ac5008e9b040812401040ac,
  0x820561504042095005f9d0304d8182540bf08001e001040ac54a0181077403f02b151506041ce00fc0ac, 0x0])))))
  (.fork (.fork (.fork (.tip (readGen [0xa0e9b58b0a86] 5 133
  [0x202081365410101ec0410274d8202022807e0551b040404300fc0aa50080808201f8158a0101010000a,
  0x10409d36080837001f81506c1010624041026ca820209100820551d040411c01040ac3608081])) (.tip
  (readGen [0x2c366ce9d50a0a88] 6 134
  [0x408116010409d2a080811601f815874101015403f02a0e825854102009c03e02a94025854102009800b,
  0x7e0541d046ca82040a2ac03095017ea00c13605f950304280050003e0275615060412300f80aa3a09615,
  0xfc0aa5008d95040819c01040aa3a080832201f8136b0a83020ab80]))) (.fork (.tip (readGen
  [0x2854a8e9b58b0a88] 9 138
  [0x2b0d8202070808204d9504040ce00fc0ac50080818002081547410102c404102b1502365410200ac008,
  0x7e0551b04041d900fc0aa3a08082d80208154a0101053803f])) (.tip (readGen [0xa0eac36a8a86] 7 135
  [0x2046007c04daa2a0c080b801f813a54101013c04202b0e82545410200a404102a0e82545410200a0013,
  0x20b4808405515040412d01040ac5454181049c03f02a8d9506040af010409d3608081400208154b0a83,
  0x2401f8158a010105e403d02a9415060417300fc09b2a08082e00208154a011b2a08102de01f8150a8a83,
  0x4a8a82040ee807e04e9b04a8a82040ee007e0562a04041a901040aa5008083500208158a811d2a08103,
  0x8204e9b])))) (.fork (.fork (.tip (readGen [0x283ab0d9b54a8a88] 6 134
  [0xfc09d2a080832201f8154a0101051004102a8e95060414000fc0ac2a080824c01f815454101022c008,
  0x208158a810106fc03f026ca82020d2807e04e9b0404198])) (.tip (readGen [0xa0eaa36b0a86] 10 139
  [0x2a9402020bb807e0561d360c082bc0208136a8a830204c008204d950404093010409b585418100b0007,
  0x10409d36080840e0208158a8101060003f]))) (.fork (.tip (readGen [0xa0e9d58b0d86] 3 131
  [0x22020813a6c101042403f02b150202080807e05628040410000fc0ac50080803a0208154741010044009,
  0x1f815854101063803f02b0d820209d807e0561d0404113010409b2a08082])) (.tip (readGen
  [0xa0d9b58b152a3a74a8a] 10 139
  [0x1040aa2a080840a0208154741282a08103d802081546c10103b4003])))))))))))

/-- The kept slots of step 23. -/
noncomputable def step23Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 0 1 [])) (.tip (readKept 1015 1 [0x1f815ca01010064001]))) (.tip (readKept 493 1
  [0x20815c7410100bc001]))) (.fork (.tip (readKept 230 1 [0x1f815c5410100fc001])) (.tip (readKept
  742 1 [0x10408004c0001])))) (.fork (.fork (.fork (.tip (readKept 122 1 [])) (.tip (readKept 1134 1
  []))) (.tip (readKept 631 1 []))) (.fork (.tip (readKept 394 1
  [0x3f02a0d8202036808204e9b040403700fc080009c003])) (.tip (readKept 837 1
  [0x7e040010001f81546c10100e4002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 74 1 [])) (.tip
  (readKept 1091 1 []))) (.tip (readKept 575 1 [0x20815c541010044001]))) (.fork (.tip (readKept 328
  1 [0x1040800420001])) (.tip (readKept 798 1 [])))) (.fork (.fork (.fork (.tip (readKept 167 1
  [0x365410203ac04102a941d06040d800fc0aa5008d9504080c7010409b2a080816a02081547410102b8009,
  0x3f0274a820209480820552804041125405fa80304d817e540bf08001100104080040c03f02a8e82])) (.tip
  (readKept 1215 1 []))) (.tip (readKept 679 1 [0x20815c74101046c001]))) (.fork (.tip (readKept 451
  1 [])) (.tip (readKept 931 1
  [0x8204e9b04040a201040a83a0808124020815474101020c03f020006200fc0800184005])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 33 1 [])) (.tip (readKept 1056 1
  [0x7e04001ba020813a54101030c002]))) (.tip (readKept 530 1 []))) (.fork (.tip (readKept 268 1
  [0x1040ae2a0808234020815c5410103a4002])) (.tip (readKept 773 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 144 1 [0xfc0ae54080821601f815ca81010214002])) (.tip (readKept 1166 1 [0xfc0800040001])))
  (.tip (readKept 657 1 []))) (.fork (.tip (readKept 431 1 [])) (.tip (readKept 878 1
  [0x1040800110001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 101 1 [0x1f8150741010090001]))
  (.tip (readKept 1113 1 []))) (.tip (readKept 599 1 []))) (.fork (.tip (readKept 367 1
  [0x20815ca81010000001])) (.tip (readKept 820 1 [])))) (.fork (.fork (.tip (readKept 199 1 []))
  (.tip (readKept 707 1 []))) (.fork (.tip (readKept 471 1 [0x1f815c741010334001])) (.tip (readKept
  988 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 14 1 [])) (.tip
  (readKept 1033 1 [0x7e0541d040409201040800184002]))) (.tip (readKept 510 1
  [0x20815c6c10100c8001]))) (.fork (.tip (readKept 246 1 [0x1f815c6c101004c001])) (.tip (readKept
  759 1 [0x20815c6c1010378001])))) (.fork (.fork (.fork (.tip (readKept 134 1 [])) (.tip (readKept
  1144 1 []))) (.tip (readKept 644 1 [0x7e0551d04040d100fc08000b4002]))) (.fork (.tip (readKept 404
  1 [0x1f81547410100c8001])) (.tip (readKept 860 1 [0x20815ca81010208001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 88 1 [])) (.tip (readKept 1102 1 [0x7e040009c01f813a5410100cc002]))) (.tip
  (readKept 587 1 [0x1f815c5410101b4001]))) (.fork (.tip (readKept 345 1 [0x10408001c4001])) (.tip
  (readKept 809 1 [])))) (.fork (.fork (.fork (.tip (readKept 182 1 [0x1f815c741010124001])) (.tip
  (readKept 1228 1 []))) (.tip (readKept 691 1 [0x20815c7410101f8001]))) (.fork (.tip (readKept 461
  1 [])) (.tip (readKept 953 1 [0xfc0800354001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 58 1 [])) (.tip (readKept 1079 1 [0x20815ca0101036c001]))) (.tip (readKept 554 1
  [0xfc09b2a08080b00208154a01010090002]))) (.fork (.tip (readKept 298 1 [0x10408002b8001])) (.tip
  (readKept 787 1 [])))) (.fork (.fork (.fork (.tip (readKept 157 1 [0x2081547410102a8001])) (.tip
  (readKept 1186 1 [0xfc0a836080810e01f81545410100d0002]))) (.tip (readKept 667 1
  [0x20815c541010460001]))) (.fork (.tip (readKept 442 1
  [0x3f02000e100fc0a82a080819001f813a6c10101cc003])) (.tip (readKept 907 1
  [0x7e0551d040412d010408003a8002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 112 1 [])) (.tip
  (readKept 1123 1 [0x20815c541010310001]))) (.tip (readKept 615 1 []))) (.fork (.tip (readKept 383
  1 [])) (.tip (readKept 829 1 [])))) (.fork (.fork (.tip (readKept 211 1 [0xfc0800010001])) (.tip
  (readKept 726 1 []))) (.fork (.tip (readKept 483 1 [])) (.tip (readKept 1000 1
  [0x7e0400126020813a6c101024803e02a0a820203c008204d95040406800fc080018c005])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept 1023 1
  [0x20815ca81010270001]))) (.tip (readKept 499 1 [0x1f815ca810101d4001]))) (.fork (.tip (readKept
  238 1 [0x20815c541010418001])) (.tip (readKept 750 1 [0x1040800158001])))) (.fork (.fork (.fork
  (.tip (readKept 127 1
  [0x40411c00fc0aa2a080821601f810007b80820551b04040f400fc0aa2a080810a02081505410101cc006,
  0x820551b])) (.tip (readKept 1138 1 [0x7e04d9504040aa00fc0aa50080807a01f81546c10100c8003]))) (.tip
  (readKept 637 1 [0xfc0ae3a0808222020815c741010308002]))) (.fork (.tip (readKept 399 1 [])) (.tip
  (readKept 850 1 [0x20815ca0101045c001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 80 1 []))
  (.tip (readKept 1097 1 []))) (.tip (readKept 581 1 []))) (.fork (.tip (readKept 337 1 [])) (.tip
  (readKept 803 1 [0x20815c5410103a4001])))) (.fork (.fork (.fork (.tip (readKept 174 1
  [0x20815c741010264001])) (.tip (readKept 1222 1 []))) (.tip (readKept 685 1
  [0x20815c7410100cc001]))) (.fork (.tip (readKept 455 1 [])) (.tip (readKept 946 1 [])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 41 1 [0x20815c6c1010054001])) (.tip (readKept 1068 1
  []))) (.tip (readKept 545 1 [0x4102a8a820207a807e04000be020815474101010c003]))) (.fork (.tip
  (readKept 290 1 [0x8204e9b04040cd00fc08001c8002])) (.tip (readKept 781 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 152 1 [])) (.tip (readKept 1179 1 [0x820551d040406b00fc0800140002]))) (.tip
  (readKept 661 1 []))) (.fork (.tip (readKept 437 1 [])) (.tip (readKept 889 1
  [0xfc080005c001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 107 1 [0x1f8154741010000001]))
  (.tip (readKept 1117 1 []))) (.tip (readKept 607 1 []))) (.fork (.tip (readKept 375 1 [])) (.tip
  (readKept 825 1 [])))) (.fork (.fork (.tip (readKept 205 1 [0x20813a54101000c001])) (.tip
  (readKept 714 1 [0xfc0800258001]))) (.fork (.tip (readKept 477 1 [0x1f815c741010328001])) (.tip
  (readKept 992 1 [0x3f02000bd00fc0aa3a0808124020815054101022c003]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 22 1 [])) (.tip (readKept 1045 1
  [0x8204d95040404d00fc08000f8002]))) (.tip (readKept 518 1 [0x208136541010090001]))) (.fork (.tip
  (readKept 256 1 [0xfc08000d8001])) (.tip (readKept 767 1 [0x1f815c541010248001])))) (.fork (.fork
  (.fork (.tip (readKept 139 1 [0x3f0274d8202087807e04e9b04040e7010408002c4003])) (.tip (readKept
  1155 1 [0x3f026ca8202053807e04d95040407e01040800120003]))) (.tip (readKept 649 1 []))) (.fork
  (.tip (readKept 409 1 [])) (.tip (readKept 866 1 [0x1040800024001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 94 1 [])) (.tip (readKept 1108 1 [0x208150541010398001]))) (.tip (readKept
  593 1 []))) (.fork (.tip (readKept 359 1 [0x20815ca01010090001])) (.tip (readKept 813 1 []))))
  (.fork (.fork (.tip (readKept 195 1 [])) (.tip (readKept 699 1 []))) (.fork (.tip (readKept 465 1
  [])) (.tip (readKept 976 1 [0x20815ca810104a4001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 66 1 [])) (.tip (readKept 1084 1
  [0x1f81547410104a80410274d8202085808204001f20208154541010320004]))) (.tip (readKept 562 1
  [0x20815ca8101000c001]))) (.fork (.tip (readKept 306 1 [0xfc08001b8001])) (.tip (readKept 793 1
  [])))) (.fork (.fork (.fork (.tip (readKept 161 1 [0x208150741010230001])) (.tip (readKept 1204 1
  [0x2098007e04e95040412f00fc080047c03f02a8a820208f00820551d2a0c082360208154541010418006,
  0x410274a82]))) (.tip (readKept 673 1 []))) (.fork (.tip (readKept 447 1 [])) (.tip (readKept 918
  1 [0x20815ca01010304001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 117 1
  [0x20815474101033c03f0274a820204c007e040012e01f81506c10101e0004])) (.tip (readKept 1129 1 [])))
  (.tip (readKept 623 1 [0x1f815c6c1010210001]))) (.fork (.tip (readKept 389 1 [])) (.tip (readKept
  833 1 [])))) (.fork (.fork (.tip (readKept 219 1 [0xfc0800018001])) (.tip (readKept 734 1 [])))
  (.fork (.tip (readKept 488 1 [])) (.tip (readKept 1006 1 [0x1f815ca0101042c001]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [])) (.tip (readKept 1019 1
  [0x20815ca010101a0001]))) (.tip (readKept 497 1 []))) (.fork (.tip (readKept 234 1
  [0x20815c541010254001])) (.tip (readKept 746 1
  [0x8204e9504040e600fc0a836080810e02081545410100d0003])))) (.fork (.fork (.fork (.tip (readKept 125
  1 [0x2081546c101046803f0274d8202068007e0552804040b301040800104004])) (.tip (readKept 1136 1
  [0x10409b2a08081be01f810005580820551d040408900fc0800158004]))) (.tip (readKept 635 1 []))) (.fork
  (.tip (readKept 396 1 [0x2081506c10102500410274d8202045807e0551b040407801040800174004])) (.tip
  (readKept 842 1 [0x1040ae54080824a020815ca8101048c002]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 77 1 [0x1040aa500808198020813654101021c002])) (.tip (readKept 1093 1
  [0x1040ae5408081b601f815ca810102a0002]))) (.tip (readKept 578 1
  [0x41026ca8202033008204000ae01f8150541010084003]))) (.fork (.tip (readKept 332 1
  [0x20813a541010230001])) (.tip (readKept 801 1 [])))) (.fork (.fork (.fork (.tip (readKept 170 1
  [0xfc0ae5408081ea020815ca810102a8002])) (.tip (readKept 1217 1
  [0xfc09d2a08081b6020813a5410102a00410274d820204e807e055280404086010408000ac005]))) (.tip (readKept
  682 1 []))) (.fork (.tip (readKept 453 1 [])) (.tip (readKept 937 1 [0x104080039c001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 37 1 [])) (.tip (readKept 1062 1 [0x10408002fc001])))
  (.tip (readKept 540 1 [0x20815ca0101003c001]))) (.fork (.tip (readKept 276 1
  [0x1f815ca01010470001])) (.tip (readKept 777 1 [])))) (.fork (.fork (.fork (.tip (readKept 148 1
  [0x1f815c74101030c001])) (.tip (readKept 1172 1 []))) (.tip (readKept 659 1 []))) (.fork (.tip
  (readKept 435 1 [])) (.tip (readKept 884 1 [0x20815ca010103c0001]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 104 1 [])) (.tip (readKept 1115 1 []))) (.tip (readKept 603 1 []))) (.fork (.tip
  (readKept 371 1 [0x1f815ca81010474001])) (.tip (readKept 822 1 [])))) (.fork (.fork (.tip
  (readKept 202 1 [0x1f815ca810103ec001])) (.tip (readKept 710 1 [0x82040014002081507410101d0002])))
  (.fork (.tip (readKept 475 1 [])) (.tip (readKept 990 1 []))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 18 1 [])) (.tip (readKept 1039 1 [0x7e0551504040d000fc08001d8002])))
  (.tip (readKept 515 1 [0x20815ca01010078001]))) (.fork (.tip (readKept 250 1 [0x1040800068001]))
  (.tip (readKept 763 1 [0x20815c6c101032c001])))) (.fork (.fork (.fork (.tip (readKept 136 1
  [0xfc0ae3608081e0020815c6c10100e8002])) (.tip (readKept 1150 1 []))) (.tip (readKept 647 1 [])))
  (.fork (.tip (readKept 407 1 [])) (.tip (readKept 864 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 90 1 [])) (.tip (readKept 1105 1 []))) (.tip (readKept 590 1
  [0x3f02000b600fc0a82a08081280208136541010210003]))) (.fork (.tip (readKept 354 1
  [0x20815ca8101006c001])) (.tip (readKept 811 1 [])))) (.fork (.fork (.tip (readKept 192 1
  [0x20815c5410101cc001])) (.tip (readKept 695 1 [0x1f815c7410103b4001]))) (.fork (.tip (readKept
  463 1 [])) (.tip (readKept 968 1 [0xfc080045403f020011400fc09d2a08081da02081505410101d0004]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 62 1 [])) (.tip (readKept 1082 1
  [0x3f02a8e8202078008204d9504040a600fc0800144003]))) (.tip (readKept 557 1 []))) (.fork (.tip
  (readKept 304 1 [])) (.tip (readKept 790 1 [0x208154741010160001])))) (.fork (.fork (.fork (.tip
  (readKept 159 1 [0x208100069008205528040407100fc0aa507418100bc003])) (.tip (readKept 1197 1 [])))
  (.tip (readKept 670 1 [0x1f8100084008204001ac01f81505410102e8003]))) (.fork (.tip (readKept 444 1
  [0x3f02a0e8202065807e0541b04040c700fc0800234003])) (.tip (readKept 913 1
  [0x20815ca81010440001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 114 1 [])) (.tip (readKept
  1126 1 []))) (.tip (readKept 619 1 [0x1f815c6c101020c001]))) (.fork (.tip (readKept 387 1 []))
  (.tip (readKept 831 1 [])))) (.fork (.fork (.tip (readKept 217 1 [])) (.tip (readKept 728 1
  [0x1f8154541010470041020011400fc0aa2a08081e801f81505410101d0004]))) (.fork (.tip (readKept 485 1
  [0x1f815c54101010c001])) (.tip (readKept 1002 1
  [0x274d8202088808204001e201f81546c10103c003e02a0a8202059808204d9504040a300fc0800114006,
  0x41])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 11 1
  [0x20815474101021c001])) (.tip (readKept 1028 1 [0x7e040011e02081505410100dc002]))) (.tip
  (readKept 502 1 []))) (.fork (.tip (readKept 242 1 [0x20815c6c1010020001])) (.tip (readKept 755 1
  [0x20815c6c101021c001])))) (.fork (.fork (.fork (.tip (readKept 130 1 [0x1f815c741010108001]))
  (.tip (readKept 1140 1
  [0x2081365410103d404102000ac00fc09d2a080810c0208154a0101019404102a8e82365410200bc005]))) (.tip
  (readKept 641 1 [0x20815c6c1010134001]))) (.fork (.tip (readKept 401 1 [])) (.tip (readKept 855 1
  [0x20815ca01010204001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 84 1 [])) (.tip (readKept
  1099 1 []))) (.tip (readKept 584 1 [0x3f02a8e820207480820541504040a600fc080027c003]))) (.fork
  (.tip (readKept 340 1 [0x1040800230001])) (.tip (readKept 806 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 178 1 [0xf80ae3a080825a01f815c741010480002])) (.tip (readKept 1226 1 []))) (.tip
  (readKept 689 1 []))) (.fork (.tip (readKept 458 1 [])) (.tip (readKept 948 1
  [0x41020012b01040800484002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 46 1
  [0x7e04000a601f8136541010054002])) (.tip (readKept 1070 1 [0x7e04e9504040eb010408002a4002])))
  (.tip (readKept 551 1 [0x20815ca01010230001]))) (.fork (.tip (readKept 296 1 [])) (.tip (readKept
  783 1 [])))) (.fork (.fork (.fork (.tip (readKept 154 1 [0x1f815c741010360001])) (.tip (readKept
  1182 1 [0x3f02a0a82020328082040007801f8150741010080003]))) (.tip (readKept 664 1
  [0x20988082040025001f815454101049803f0274a820208c807e0551d2a0c0822c020813a541010438006,
  0x3f02a8a82]))) (.fork (.tip (readKept 439 1 [])) (.tip (readKept 898 1
  [0x41020007c01040a82a08080da020813654101019c003]))))) (.fork (.fork (.fork (.fork (.tip (readKept
  109 1 [0x3f0274a820202e007e0541d040403700fc08000d4003])) (.tip (readKept 1119 1 []))) (.tip
  (readKept 611 1 [0x1f815c6c10100a4001]))) (.fork (.tip (readKept 379 1 [])) (.tip (readKept 827 1
  [])))) (.fork (.fork (.tip (readKept 207 1 [0x1f813a541010000001])) (.tip (readKept 720 1
  [0x1040800164001]))) (.fork (.tip (readKept 480 1 [0x7e04000aa01f813a5410100bc002])) (.tip
  (readKept 997 1 [0x20815ca81010294001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 27 1 [0x7e040001a01f8136541010030002])) (.tip (readKept 1050 1
  [0x3f0200090010409d2a08080d202081505410100fc003]))) (.tip (readKept 524 1 []))) (.fork (.tip
  (readKept 262 1 [0x3f02a8a82020678082040011c020813654101020c003])) (.tip (readKept 771 1 []))))
  (.fork (.fork (.fork (.tip (readKept 142 1 [])) (.tip (readKept 1161 1 [0x10408003b0001]))) (.tip
  (readKept 653 1 []))) (.fork (.tip (readKept 429 1 [])) (.tip (readKept 872 1
  [0x1040800094001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 98 1 [])) (.tip (readKept 1111
  1 []))) (.tip (readKept 595 1 []))) (.fork (.tip (readKept 362 1 [0x104080000c001])) (.tip
  (readKept 817 1 [0x20815c6c10100e4001])))) (.fork (.fork (.tip (readKept 197 1 [])) (.tip
  (readKept 703 1 []))) (.fork (.tip (readKept 467 1 [])) (.tip (readKept 981 1
  [0x20815ca81010394001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 70 1
  [0x20815c6c101012c001])) (.tip (readKept 1087 1 [0x1f815ca01010320001]))) (.tip (readKept 568 1
  []))) (.fork (.tip (readKept 311 1 [0x3f0274a82020968082040024e01f813a541010480003])) (.tip
  (readKept 795 1 [0x20815c5410101e0001])))) (.fork (.fork (.fork (.tip (readKept 164 1 [])) (.tip
  (readKept 1210 1 [0x20815ca01010398001]))) (.tip (readKept 675 1
  [0xfc0ae2a080823801f815c5410103d0002]))) (.fork (.tip (readKept 449 1 [])) (.tip (readKept 923 1
  [0x20815ca010103b8001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 119 1
  [0x7e040013601f813a541010264002])) (.tip (readKept 1131 1 [0x20815c541010080001]))) (.tip
  (readKept 627 1 []))) (.fork (.tip (readKept 391 1 [])) (.tip (readKept 835 1 [])))) (.fork (.fork
  (.tip (readKept 225 1 [0x104080002c001])) (.tip (readKept 736 1 [0x1040800404001]))) (.fork (.tip
  (readKept 491 1 [])) (.tip (readKept 1010 1 [0x1f815ca01010444001])))))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 1017 1
  [0x20815ca01010130001]))) (.tip (readKept 495 1 []))) (.fork (.tip (readKept 232 1 [])) (.tip
  (readKept 745 1 [])))) (.fork (.fork (.fork (.tip (readKept 124 1 [])) (.tip (readKept 1135 1
  []))) (.tip (readKept 633 1 []))) (.fork (.tip (readKept 395 1 [])) (.tip (readKept 840 1
  [0x1f815ca81010128001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 76 1 [])) (.tip (readKept
  1092 1 [0x4040f5010408002b404102a940202054008204e9b040408200fc09b2a08080e202081546c10100c8006,
  0x7e04d95]))) (.tip (readKept 577 1 []))) (.fork (.tip (readKept 331 1 [])) (.tip (readKept 799 1
  [0x1f815c5410102cc001])))) (.fork (.fork (.fork (.tip (readKept 168 1 [0x20815ca8101037c001]))
  (.tip (readKept 1216 1 [0x20813a541010370001]))) (.tip (readKept 681 1 []))) (.fork (.tip
  (readKept 452 1 [0xfc0aa3a080819802081505410102c8002])) (.tip (readKept 934 1
  [0x104080011c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 35 1 [])) (.tip
  (readKept 1059 1 [0x7e040017001f8154541010294002]))) (.tip (readKept 535 1
  [0x20815c541010330001]))) (.fork (.tip (readKept 273 1
  [0x208100083808204d9504040f000fc0a82a08081d201f81365410100e8004])) (.tip (readKept 775 1 []))))
  (.fork (.fork (.fork (.tip (readKept 146 1 [0x20815c741010408001])) (.tip (readKept 1169 1
  [0x20815ca01010008001]))) (.tip (readKept 658 1 [0x7e040024c01f813a541010458002]))) (.fork (.tip
  (readKept 433 1 [])) (.tip (readKept 881 1 [0x3f0274d820204900820541504040780104080018c003])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 102 1 [])) (.tip (readKept 1114 1
  [0x2081545410104c003f02a8e820208f007e04002180208154741010418004]))) (.tip (readKept 601 1
  [0x20815c54101022c001]))) (.fork (.tip (readKept 369 1 [0x1f815ca810103bc001])) (.tip (readKept
  821 1 [])))) (.fork (.fork (.tip (readKept 200 1 [0x1f815ca81010274001])) (.tip (readKept 709 1
  []))) (.fork (.tip (readKept 473 1 [0xfc0ae3a0808260020815c7410104bc002])) (.tip (readKept 989 1
  [0x82040011e01f8150741010170041020003b00f80a82a080806e0208136541010064005]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 16 1 [])) (.tip (readKept 1036 1
  [0x1040aa3a0808222020815074101042803f0200104010409d3608081e0020813a5410101a8005]))) (.tip
  (readKept 512 1 [0xfc0aa3608081b602081546c10102a003f020005e00fc0aa3a080807201f81506c10100c8005])))
  (.fork (.tip (readKept 248 1 [0x20815c6c1010050001])) (.tip (readKept 761 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 135 1
  [0x10409b2a080823401f813a6c1010428041026ca8202074807e040017201f81506c10100e8005])) (.tip (readKept
  1147 1 []))) (.tip (readKept 645 1 []))) (.fork (.tip (readKept 405 1 [0x1f815c741010224001]))
  (.tip (readKept 862 1 [0x20815ca01010284001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 89 1
  [])) (.tip (readKept 1103 1 []))) (.tip (readKept 589 1 []))) (.fork (.tip (readKept 351 1
  [0x7e04000a80208154541010058002])) (.tip (readKept 810 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 184 1 [0x20815ca81010268001])) (.tip (readKept 1229 1 [0x1f813a541010008001]))) (.tip
  (readKept 693 1 [0x20815c74101029c001]))) (.fork (.tip (readKept 462 1
  [0x7e0551d040413100fc0800388002])) (.tip (readKept 965 1
  [0x20010d00fc080041c03f026ca820207800820541504040e900fc09d2a08080c802081365410100e8006,
  0x41])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 60 1 [])) (.tip (readKept 1081 1
  []))) (.tip (readKept 556 1 [0x3f02a8a820203a8082040006201f8154741010058003]))) (.fork (.tip
  (readKept 301 1 [0x1040800448001])) (.tip (readKept 789 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 158 1 [])) (.tip (readKept 1194 1 [0x20815ca010100f4001]))) (.tip (readKept 669 1 [])))
  (.fork (.tip (readKept 443 1 [])) (.tip (readKept 910 1 [0xfc0800464001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 113 1 [0x7e0551b04040cf01040800220002])) (.tip (readKept 1125 1 []))) (.tip
  (readKept 617 1 [0x20815c6c1010198001]))) (.fork (.tip (readKept 385 1 [])) (.tip (readKept 830 1
  [])))) (.fork (.fork (.tip (readKept 214 1 [0x10408002bc001])) (.tip (readKept 727 1
  [0x6002081365410104b80410274a820209180820551d046ca820408d80820551d0404113010408003e8006,
  0xfc09b2a08082]))) (.fork (.tip (readKept 484 1
  [0x8205515040409d01040a82a080808602081365410100e4003])) (.tip (readKept 1001 1 [])))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 10 1 [])) (.tip (readKept 1025 1
  [0x1040800060001]))) (.tip (readKept 501 1 [0x820551d040407800fc08000b0002]))) (.fork (.tip
  (readKept 240 1 [0x20815c541010340001])) (.tip (readKept 753 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 128 1 [0x20815c741010170001])) (.tip (readKept 1139 1 []))) (.tip (readKept 639 1
  [0x1040ae3a0808244020815c741010414002]))) (.fork (.tip (readKept 400 1
  [0x7e04e9b04040ca010408001e4002])) (.tip (readKept 852 1 [0x7e0541b04040cb01040800300002])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 82 1 [])) (.tip (readKept 1098 1 []))) (.tip (readKept
  583 1 []))) (.fork (.tip (readKept 339 1 [0x10408001bc001])) (.tip (readKept 805 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 176 1 [0x1f815c741010190001])) (.tip (readKept 1224 1
  [0x20815ca81010218001]))) (.tip (readKept 687 1 [0x1f815c7410103f8001]))) (.fork (.tip (readKept
  457 1 [])) (.tip (readKept 947 1
  [0x208154a010104b803f02a8e8202080807e04001f8020813a6c1010390004])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 43 1 [0x820400044020813654101004c002])) (.tip (readKept 1069 1
  [0x7e0551504040e600fc09d36080816401f81547410100d0003]))) (.tip (readKept 546 1 []))) (.fork (.tip
  (readKept 293 1 [0x104080044c001])) (.tip (readKept 782 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 153 1
  [0x547411b2a08101b00208154a0e8302065007e04d9504040c600fc0aa3a080815e01f81507410101fc009,
  0x1f8100096008204e95040411d00f809b2a080822401f8154a011b2a081022001f01])) (.tip (readKept 1180 1
  []))) (.tip (readKept 663 1 []))) (.fork (.tip (readKept 438 1
  [0x4102a94020204380820551d040407a01040800180003])) (.tip (readKept 892 1
  [0x3f026ca8202014807e040003e0208150541010044003]))))) (.fork (.fork (.fork (.fork (.tip (readKept
  108 1 [])) (.tip (readKept 1118 1 [0x1040aa36080819802081505410100d0002]))) (.tip (readKept 609 1
  []))) (.fork (.tip (readKept 377 1 [])) (.tip (readKept 826 1 [])))) (.fork (.fork (.tip (readKept
  206 1 [])) (.tip (readKept 717 1 [0xfc08004b4001]))) (.fork (.tip (readKept 479 1 [])) (.tip
  (readKept 995 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 24 1
  [0x8204d9504040080104080001c002])) (.tip (readKept 1048 1 [0x20815ca01010298001]))) (.tip
  (readKept 521 1 []))) (.fork (.tip (readKept 259 1 [0x1040800100001])) (.tip (readKept 769 1
  [])))) (.fork (.fork (.fork (.tip (readKept 140 1 [])) (.tip (readKept 1159 1 []))) (.tip
  (readKept 651 1 []))) (.fork (.tip (readKept 426 1 [0x7e04e9b040408900fc08001dc002])) (.tip
  (readKept 869 1 [0xfc0800070001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 96 1 [])) (.tip
  (readKept 1109 1 []))) (.tip (readKept 594 1 [0x3f02a8a820208d00820400160020813654101012c003])))
  (.fork (.tip (readKept 361 1 [0x104080008c001])) (.tip (readKept 815 1 [0x1f815c6c10101e8001]))))
  (.fork (.fork (.tip (readKept 196 1 [])) (.tip (readKept 701 1 [0x20815ca81010424001]))) (.fork
  (.tip (readKept 466 1 [0x3f02a8a820206f80820541504040cc00fc0800118003])) (.tip (readKept 978 1
  [0x8205515040411800fc08003f4002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 68 1
  [0x20815c6c1010288001])) (.tip (readKept 1085 1 [0x20815ca010101a8001]))) (.tip (readKept 565 1
  []))) (.fork (.tip (readKept 309 1 [0x20815ca810102a8001])) (.tip (readKept 794 1
  [0x1f8150741010008001])))) (.fork (.fork (.fork (.tip (readKept 162 1 [0x20815c7410100c0001]))
  (.tip (readKept 1207 1 [0x41020010000fc09d2a08081fc0208154541010310003]))) (.tip (readKept 674 1
  [0x1f815474101047003f02a8a8202084807e0551d04040f4010408001b0004]))) (.fork (.tip (readKept 448 1
  [])) (.tip (readKept 920 1 [0x1f813a54101044404102000d3010409d2a080818401f8150541010254004])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 118 1 [])) (.tip (readKept 1130 1 []))) (.tip
  (readKept 625 1 []))) (.fork (.tip (readKept 390 1 [0x7e040007002081506c1010084002])) (.tip
  (readKept 834 1 [0x20813a5410102a8001])))) (.fork (.fork (.tip (readKept 222 1 [0x1040800028001]))
  (.tip (readKept 735 1 []))) (.fork (.tip (readKept 489 1 [0x20815c541010058001])) (.tip (readKept
  1008 1 [0xfc0ae3a080821401f815c741010408002]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 6 1 [])) (.tip (readKept 1021 1 [0x1f815ca0101028c001]))) (.tip
  (readKept 498 1 [0x20815474101000c001]))) (.fork (.tip (readKept 236 1 [0x1f815c5410103fc001]))
  (.tip (readKept 747 1 [0xfc08002d4001])))) (.fork (.fork (.fork (.tip (readKept 126 1 [])) (.tip
  (readKept 1137 1 []))) (.tip (readKept 636 1 [0x4102a0a820206080820541d04040ba010408001ec003])))
  (.fork (.tip (readKept 397 1 [])) (.tip (readKept 847 1
  [0x410274d8202097807e040024802081506c1010378003]))))) (.fork (.fork (.fork (.fork (.tip (readKept
  78 1 [])) (.tip (readKept 1095 1 []))) (.tip (readKept 579 1 [0x20815c541010084001]))) (.fork
  (.tip (readKept 333 1 [0x7e0400176020815454101010c002])) (.tip (readKept 802 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 172 1 [0x1f815c741010260001])) (.tip (readKept 1220 1
  [0x20815ca010100a8001]))) (.tip (readKept 683 1 [0x1f815c7410103ac001]))) (.fork (.tip (readKept
  454 1 [0x7e040011401f813a5410100c0002])) (.tip (readKept 943 1
  [0x2a8e8202081008204001e4021015454101034003f02a940202052807e04d95040409a010408001d8006,
  0x41])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 39 1 [])) (.tip (readKept 1065 1
  [0x7e040023c020813a54101046c002]))) (.tip (readKept 543 1 []))) (.fork (.tip (readKept 281 1
  [0x104080035c001])) (.tip (readKept 779 1 [])))) (.fork (.fork (.fork (.tip (readKept 150 1
  [0x1f815ca81010488001])) (.tip (readKept 1177 1 [0x20815ca010100d0001]))) (.tip (readKept 660 1
  [0x8204001c001f813a541010124002]))) (.fork (.tip (readKept 436 1
  [0x8204e9b04040b301040800278002])) (.tip (readKept 886 1 [0x1040800098001]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 106 1 [])) (.tip (readKept 1116 1
  [0x82040019c01f8154741010310002]))) (.tip (readKept 605 1 []))) (.fork (.tip (readKept 373 1 []))
  (.tip (readKept 823 1 [0x20815ca81010390001])))) (.fork (.fork (.tip (readKept 204 1 [])) (.tip
  (readKept 711 1 [0x7e04d95040409200fc08000b8002]))) (.fork (.tip (readKept 476 1
  [0x2000b401040aa50080814e020815474101022404102a0d8202043807e04000ac02081507410100cc007,
  0xfc080032403f])) (.tip (readKept 991 1
  [0x1f810006d0082040017a01f015054101022c03f020007d010409b2a080809801f8150741010108006])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 20 1 [])) (.tip (readKept 1042 1
  [0x7e0551d040409200fc08001f4002]))) (.tip (readKept 517 1 [0x1040800364001]))) (.fork (.tip
  (readKept 253 1 [0xfc0800048001])) (.tip (readKept 765 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 138 1 [])) (.tip (readKept 1153 1 [0x1f8154541010330001]))) (.tip (readKept 648 1
  [0x4102a0d820209700820551d04a0d820408d80820541d04040de00fc08002f0004]))) (.fork (.tip (readKept
  408 1 [0x1f8154741010370001])) (.tip (readKept 865 1 [0x1040aa360808164020813a6c10100d0002])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 92 1 [])) (.tip (readKept 1107 1 []))) (.tip (readKept
  591 1 [0x20815c541010250001]))) (.fork (.tip (readKept 356 1 [0xfc08002dc001])) (.tip (readKept
  812 1 [0x20815074101021c001])))) (.fork (.fork (.tip (readKept 194 1 [])) (.tip (readKept 697 1
  [0x20815c741010438001]))) (.fork (.tip (readKept 464 1
  [0x3f02a8e820208c007e05515040411001040800314003])) (.tip (readKept 971 1
  [0x20815ca0101048c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 64 1 [])) (.tip
  (readKept 1083 1 []))) (.tip (readKept 559 1 [0x10408000a0001]))) (.fork (.tip (readKept 305 1
  [0x7e04d9504040db01040aa50080815401f815454101003c003])) (.tip (readKept 791 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 160 1 [])) (.tip (readKept 1202 1 [0x20815ca81010370001]))) (.tip (readKept
  671 1 [0x20815c5410102e8001]))) (.fork (.tip (readKept 445 1 [0x1f815c6c1010344001])) (.tip
  (readKept 915 1 [0x1040800318001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 116 1 []))
  (.tip (readKept 1127 1 [0x1f815c5410101ac001]))) (.tip (readKept 621 1 [0x20815c6c101019c001])))
  (.fork (.tip (readKept 388 1 [0x820541b040401101040800038002])) (.tip (readKept 832 1
  [0x10409d3608081cc01f81545410102c8002])))) (.fork (.fork (.tip (readKept 218 1
  [0x1f815474101036c001])) (.tip (readKept 731 1 [0xfc08004a8001]))) (.fork (.tip (readKept 487 1
  [])) (.tip (readKept 1003 1 [0x820541504040b301040800114002])))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 12 1 [])) (.tip (readKept 1031 1 []))) (.tip (readKept 505 1
  []))) (.fork (.tip (readKept 244 1 [0x1f815c6c1010030001])) (.tip (readKept 757 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 132 1 [0x1f815c7410101a4001])) (.tip (readKept 1141 1
  [0x1f815ca01010194001]))) (.tip (readKept 643 1 []))) (.fork (.tip (readKept 403 1 [])) (.tip
  (readKept 857 1 [0x3f0274d8202053807e040012201f81546c10101e8003]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 86 1 [])) (.tip (readKept 1101 1 []))) (.tip (readKept 585 1 []))) (.fork (.tip
  (readKept 342 1 [0xfc08001c0001])) (.tip (readKept 807 1 [0x20815c5410101d0001])))) (.fork (.fork
  (.fork (.tip (readKept 180 1 [0x20815c741010458001])) (.tip (readKept 1227 1
  [0x20813a541010160001]))) (.tip (readKept 690 1 [0xfc0a83a08081b602081507410100f4002]))) (.fork
  (.tip (readKept 459 1 [])) (.tip (readKept 951 1 [0x20815ca010104b804102b94025474102046c002]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 52 1
  [0x3f02a0e8202045808204000b401f813a541010108003])) (.tip (readKept 1076 1
  [0x82040016801f81506c101021c002]))) (.tip (readKept 553 1 [0x104080016c001]))) (.fork (.tip
  (readKept 297 1 [0x20813a5410102c8001])) (.tip (readKept 785 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 156 1 [])) (.tip (readKept 1183 1 []))) (.tip (readKept 665 1 []))) (.fork (.tip
  (readKept 441 1 [])) (.tip (readKept 904 1 [0x4102000e300fc08002f8002]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 110 1 [])) (.tip (readKept 1121 1 []))) (.tip (readKept 613 1 []))) (.fork
  (.tip (readKept 381 1 [])) (.tip (readKept 828 1 [0x1f813a6c10100f4001])))) (.fork (.fork (.tip
  (readKept 208 1 [0x1040800004001])) (.tip (readKept 723 1 [0x104080038c001]))) (.fork (.tip
  (readKept 481 1 [])) (.tip (readKept 999 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 30 1 [0x8204000a40208136541010050002])) (.tip (readKept 1053 1
  [0x3f0274a8202081007e04001e601f8154741010340003]))) (.tip (readKept 527 1 []))) (.fork (.tip
  (readKept 265 1 [0x20810007400820551d04040cf010409b2a080814401f813a541010260004])) (.tip (readKept
  772 1 [])))) (.fork (.fork (.fork (.tip (readKept 143 1
  [0x40412200fc08003e003f02a8d8202068808204d95040409c01040aa50080810a02081545410101cc006,
  0x8204e9b])) (.tip (readKept 1164 1 [0x20815ca81010160001]))) (.tip (readKept 655 1 []))) (.fork
  (.tip (readKept 430 1 [0x1f8154741010078001])) (.tip (readKept 875 1 [0xfc0800074001]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 100 1 [])) (.tip (readKept 1112 1
  [0x4040db00fc09d2a080815001f813a6c101027404102a940202043007e04000560208150541010080006,
  0x8204e95]))) (.tip (readKept 597 1 [0x20815c5410100dc001]))) (.fork (.tip (readKept 364 1
  [0xfc0800014001])) (.tip (readKept 819 1 [])))) (.fork (.fork (.tip (readKept 198 1 [])) (.tip
  (readKept 705 1 []))) (.fork (.tip (readKept 469 1 [0x20815c74101043c001])) (.tip (readKept 986 1
  [0x20815ca01010290001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 72 1 [])) (.tip
  (readKept 1089 1 [0x1f815ca0101031c001]))) (.tip (readKept 573 1 []))) (.fork (.tip (readKept 323
  1 [0x20815ca010102c8001])) (.tip (readKept 797 1 [])))) (.fork (.fork (.fork (.tip (readKept 166 1
  [])) (.tip (readKept 1212 1 [0x410274a820203f007e05515040406b00fc080013c003]))) (.tip (readKept
  677 1 [0x1f815c5410104c4001]))) (.fork (.tip (readKept 450 1 [0x8204001ec01f813a541010360002]))
  (.tip (readKept 925 1 [0x20813a5410104880410274a820208280820551504040ff00fc0800350004]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 120 1 [])) (.tip (readKept 1133 1 []))) (.tip (readKept 629 1
  []))) (.fork (.tip (readKept 393 1 [])) (.tip (readKept 836 1 [0x20813a541010090001])))) (.fork
  (.fork (.tip (readKept 228 1 [0x1f815c54101033c001])) (.tip (readKept 739 1 [0xfc08001fc001])))
  (.fork (.tip (readKept 492 1 [])) (.tip (readKept 1012 1
  [0x7e0551d040412a01040800484002])))))))))))

/-- The pivots of step 23. -/
noncomputable def step23Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 365 368 1 1 [] [])) (.tip (readPivot 1106 1209 1 1
  [0xfc09d2a08081fc0208154541010310002]
  [0x10bc03f02a94023a541020bb003f02a0e9506042e400fc09d3609515040814101040aa3a54181035c007,
  0xa80bf3a05f9502fc18012e003e0275515060449701040aa5054181]))) (.tip (readPivot 814 839 1 (-1)
  [0x2081546c10100e4001] [0x150182040068c01f813aa8d8302100808204daa50542010574003]))) (.fork (.tip
  (readPivot 65 261 1 1 [] [0x1503040800410001])) (.tip (readPivot 762 854 1 1 []
  [0x1b03040800d54001])))) (.fork (.fork (.fork (.tip (readPivot 1074 1132 1 1 [] [])) (.tip
  (readPivot 715 179 1 (-1) [] [0x1f8154a011b2a08107540208154741010e30002]))) (.tip (readPivot 523
  525 1 (-1) [] [0x2e02fc0800830001]))) (.fork (.tip (readPivot 507 509 1 1 []
  [0x2e030408007f0001])) (.tip (readPivot 317 319 1 (-1) [] [0x2e02fc08004f8001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 792 1168 1 (-1) [] [0x1d02fc080123c001])) (.tip (readPivot 911 914
  1 1 [] [0x4e020813a541010f4c04102a9402021ca008204d9504042ec01040aa2a080842a01f81547410104ac006,
  0x10409b2a08088]))) (.tip (readPivot 606 1052 1 (-1) [0xfc09d2a08080d201f81505410100fc002]
  [0x6043a4010409b3a541810dc803f0274d9506042c800fc0aa3a09415040803800fc0aa505418100d4008,
  0xa00c13a060950304180106c03f02a8e95060441300fc0a83a54181102804102a0e95]))) (.fork (.tip (readPivot
  1120 1181 1 1 [] [0x1503040801270001])) (.tip (readPivot 56 241 1 (-1) []
  [0x3f02a0a8202212007e0551b040420900fc0aa5008083f201f813a6c10102f8004])))) (.fork (.fork (.fork
  (.tip (readPivot 299 163 1 (-1) [] [])) (.tip (readPivot 780 744 1 (-1) [] [0x1502fc0800b9c001])))
  (.tip (readPivot 278 280 1 1 [] [0x2e0304080045c001]))) (.fork (.tip (readPivot 93 344 1 1 []
  [0x150304080055c001])) (.tip (readPivot 957 885 1 (-1) []
  [0xfc0aa3a08088f001f81506c1010474002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  209 243 1 (-1) [] [0x7e0541d04040dc00fc0aa3a08081a80208136541010064003])) (.tip (readPivot 456 330
  1 (-1) [] [0x1502fc0800524001]))) (.tip (readPivot 55 57 1 (-1) [] [0x2e02fc08000e0001]))) (.fork
  (.tip (readPivot 700 1157 1 (-1) [] [0x1d02fc0801210001])) (.tip (readPivot 1060 1088 1 (-1) []
  [0x2081546c101121c001])))) (.fork (.fork (.fork (.tip (readPivot 496 561 1 1 []
  [0x1d030408008c0001])) (.tip (readPivot 973 975 1 1 [] [0x2e03040800f38001]))) (.tip (readPivot
  1077 1094 1 (-1) [] [0x10409d36080868c01f81546c101080403f02a940236541020568003]))) (.fork (.tip
  (readPivot 899 1020 1 1 [] [0xfc0aa3a080882c020813a541010b20002])) (.tip (readPivot 67 267 1 1
  [0x820551d04040cf010409b2a080814401f813a541010260003]
  [0x7e540bf060010a00fc0aa5008e950408104540609d0304d817e540bf08000bb00fc0aa3a6c18100e000b,
  0x4801f81546ca83021bd00820541b2a0c086e4020815074a8302164007e0551d04a0d82040fb2a0304d81,
  0x1f8154741282a081082c01f813a6ca8302205008204e9b2a0c087]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 432 1027 1 (-1) [] [0x1502fc0801008001])) (.tip (readPivot 315 668 1 1 []
  [0xa601f815474101085403f026ca82020d4008205415040414101040aa50080827c020813a5410104ac007,
  0x8204e9b040442f00fc0aa2a08087]))) (.tip (readPivot 257 173 1 (-1) []
  [0x3f026ca82021d2007e0541d04042c801040aa3a080820e0208154a01010410004]))) (.fork (.tip (readPivot
  1162 1165 1 1 [] [0x8205528040448f00f809b2a080846001f81365410105a8003])) (.tip (readPivot 294 155
  1 (-1) [] [0x1040a83a080825601f813654101035c002])))) (.fork (.fork (.tip (readPivot 414 416 1 1 []
  [0x2e0304080067c001])) (.tip (readPivot 115 1061 1 1 [0x208154541010294001]
  [0xa80bf0200424010409d360951504083ec00fc0aa505418107e4003]))) (.fork (.tip (readPivot 418 796 1 1
  [] [0x1040aa3a08083ec02081546c1010694002])) (.tip (readPivot 962 964 1 (-1) []
  [0x2e02fc0800f0c001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 3 213 1 1
  [] [0x1503040800350001])) (.tip (readPivot 1032 1038 1 1
  [0x820541d040410200fc09d3608081e001f813a5410101a8003]
  [0x20040d010409d546c1810f000410275515060439901040a83a08d9504082cb010409d506c1810474008,
  0x820551d360c088f0020815474a830221200820542a3a0c08820540c1]))) (.tip (readPivot 887 624 1 (-1) []
  [0x8205528040437a00fc0aa3608086e401f8150541010694003]))) (.fork (.tip (readPivot 382 880 1 (-1) []
  [0x1502fc0800dbc001])) (.tip (readPivot 1066 1124 1 1 []
  [0x1040a82a080885e020813a54101035c002])))) (.fork (.fork (.fork (.tip (readPivot 357 360 1 1 []
  [0x10409b2a080891e0208154a010105a8002])) (.tip (readPivot 758 849 1 1 [0x1f81506c1010378001]
  [0xa00bf020035000fc0aa5074d8402170807e04ea8360c08470a80c12a05f82506c101048c004]))) (.tip
  (readPivot 984 987 1 1 []
  [0x3f0274d8202261007c055282a0c082ba01f8154a011d2a08102b401f813a541010550004]))) (.fork (.tip
  (readPivot 712 177 1 1 [] [])) (.tip (readPivot 963 824 1 (-1) [] [0xfc0a8546c181048c001])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 223 249 1 (-1) [] [0x1f813a6c10103f8001])) (.tip
  (readPivot 123 730 1 1 [0xfc0aa2a08081e801f81505410101d0002]
  [0x3a6c12a2a08108420208136a8a83021a6aa02fc0800b6403f0275415060420c00fc0a836541810480005,
  0x1f81]))) (.tip (readPivot 31 592 1 1 [] [0x820541b04041a500fc09d2a0808208020813a6c10100d4003])))
  (.fork (.tip (readPivot 97 353 1 1 [0x1f8154541010058001] [0x1f813aa8a8302116aa02fc0800580002]))
  (.tip (readPivot 610 927 1 (-1) [] [0x1502fc0800e78001])))) (.fork (.fork (.tip (readPivot 1175
  1178 1 (-1) [] [])) (.tip (readPivot 754 1078 1 (-1) [0x1f81506c101021c001]
  [0x1b02fc08010d4041026d415060421f01040aa506c18107f0003]))) (.fork (.tip (readPivot 271 808 1 1 []
  [])) (.tip (readPivot 274 676 1 (-1) [] [0x20813a6c1011084001])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 212 245 1 (-1) [] [0xfc0aa5008081c401f815074101037c002])) (.tip (readPivot
  1171 1173 1 1 [] [0x2e03040801250001]))) (.tip (readPivot 549 552 1 (-1) []
  [0x7e055282a0c0845a01f8154a010108a8002]))) (.fork (.tip (readPivot 896 1018 1 1 []
  [0x1040aa2a080882c01f8150741010410002])) (.tip (readPivot 533 536 1 (-1) []
  [0x1f81546c101127004102a8a8202242007e05528040421f00fc0a82a080843402081365410107f0005])))) (.fork
  (.fork (.fork (.tip (readPivot 434 503 1 (-1) [] [0x1502fc08007d8001])) (.tip (readPivot 1185 1187
  1 (-1) [] [0x2e02fc0801288001]))) (.tip (readPivot 1196 1198 1 (-1) [] [0x2e02fc08012b4001])))
  (.fork (.tip (readPivot 1158 1160 1 (-1) [] [0x2e02fc080121c001])) (.tip (readPivot 788 1163 1
  (-1) [] [0x1d02fc0801228001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 376 871 1 (-1) []
  [0x1502fc0800d98001])) (.tip (readPivot 966 277 1 (-1) []
  [0x7e0551d040448701040aa2a080879202081546c1010d34003]))) (.tip (readPivot 279 1024 1 1 [] [])))
  (.fork (.tip (readPivot 251 129 1 (-1) []
  [0x1f813a6c1010dbc03f02a8e82021b4807e04d95040410100fc0aa5008081fc020813a5410100c8005])) (.tip
  (readPivot 1200 1203 1 (-1) []
  [0x3f026d515060422d00fc09b2a080845401f8154a0101081803f02a940236541020594004])))) (.fork (.fork
  (.tip (readPivot 1122 1184 1 1 [0x1f8150741010080001]
  [0x820541d2a0c08984a00c13a060950304180127c002])) (.tip (readPivot 567 569 1 1 []
  [0x2e030408008e0001]))) (.fork (.tip (readPivot 586 900 1 (-1)
  [0x1040a82a08080da020813654101019c002]
  [0x68804102a0e95060410100fc09d3609415040803200fc0aa3a09415040802f01040aa5054181007c009,
  0x46ca8204201280304d8182540c1060038300fc0aa36541810ddc03f02a0d95060436f00f809b5054181,
  0x7e0551d])) (.tip (readPivot 336 338 1 1 [] [0x2e03040800544001])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1167 1170 1 (-1) [] [])) (.tip (readPivot 1034 147 1
  (-1) [] [0x7e04e95040441e01040aa3a08088200208136541010b2c003]))) (.tip (readPivot 858 861 1 1 []
  [0x7e055280404346010409b54541810574002]))) (.fork (.tip (readPivot 254 131 1 (-1) []
  [0x1f8136541010410001])) (.tip (readPivot 993 638 1 (-1) []
  [0x82055280404410010409b2a080871201f81505410107e4003])))) (.fork (.fork (.fork (.tip (readPivot 34
  45 1 1 [0x20813654101004c001]
  [0x2a0c086d801f813a6ca830207d80820551d046ca8204071008205528046ca820406f9b02fc08000b0005,
  0x820541b])) (.tip (readPivot 944 151 1 (-1) []
  [0x10409d3608087860208150a8e83021d5008204e95040439e00fc0aa36080846a01f815454101083c005]))) (.tip
  (readPivot 879 69 1 1 [] [0x3f0274d8202205007e0551b040437a01040a83608086e401f81365410102ec004])))
  (.fork (.tip (readPivot 614 933 1 (-1) [0x1040800184001] [0x6c0bf2a06082002051b02fc0800e90002]))
  (.tip (readPivot 529 531 1 1 [] [0x2e03040800848001]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 61 255 1 1 [] [0x15030408003f8001])) (.tip (readPivot 75 303 1 1 []
  [0x15030408004b8001]))) (.tip (readPivot 929 768 1 (-1) []
  [0x10409d2a08088360208150741010e90002]))) (.fork (.tip (readPivot 23 32 1 (-1)
  [0x208136541010050001]
  [0x820541b2a0c086ee0208154a011b2a08106de01f813a6ca830207f1b0304080007c004])) (.tip (readPivot 548
  550 1 (-1) [] [0x2e02fc0800894001])))) (.fork (.fork (.tip (readPivot 508 511 1 1 [] [])) (.tip
  (readPivot 321 324 1 (-1) [] [0x7e0551d040421a00fc09b2a080835601f8150541010518003]))) (.fork (.tip
  (readPivot 141 292 1 1 [] [0x1b0304080048c001])) (.tip (readPivot 996 945 1 (-1)
  [0x21015454101034003f02a940202052807e04d95040409a010408001d8004]
  [0x4082cb00fc09b5454181082403f02a151506041f900fc09b3a54181045c03e0274d82545410202f8009,
  0x2a0c08848a80bf2a0608200208007e055280474d82041f62a0304d817e540c106003b000fc0aa3a08d95,
  0x7e05528])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 15 224 1 1 []
  [0x150304080037c001])) (.tip (readPivot 932 1009 1 1 [0x1040800408001]
  [0x20815474101104004102a8e82021d8007e0552804043a7010409b2a0808596020813a6c1010474005]))) (.tip
  (readPivot 325 327 1 1 [] [0x2e03040800518001]))) (.fork (.tip (readPivot 838 841 1 1 [] []))
  (.tip (readPivot 282 478 1 (-1) []
  [0x3f02a8e8202213808204e9b04041a8010409b2a080825601f815074101035c004])))) (.fork (.fork (.fork
  (.tip (readPivot 1218 1221 1 (-1) [] [])) (.tip (readPivot 770 733 1 (-1) []
  [0x1502fc0800b70001]))) (.tip (readPivot 1156 310 1 1 [] [0x208154a01010550001]))) (.fork (.tip
  (readPivot 1051 1086 1 (-1) [] [])) (.tip (readPivot 630 909 1 1 [] [0x1503040800e30001])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 59 252 1 1 [] [0x15030408003ec001])) (.tip (readPivot
  266 269 1 (-1) [0x10408003a4001]
  [0x20813a6c101107803f0274a8202165807e05515040411700fc0a82a080822401f81546c10102f8005]))) (.tip
  (readPivot 263 185 1 (-1) [] [0x208154741010b2c001]))) (.fork (.tip (readPivot 111 54 1 1
  [0x1f813a541010108001] [0x20813a6ca83020821d02fc08000d4002])) (.tip (readPivot 940 942 1 (-1) []
  [0x2e02fc0800eb4001])))) (.fork (.fork (.tip (readPivot 882 137 1 (-1) [] [])) (.tip (readPivot
  318 672 1 (-1) [] [0x8204e9b040443200fc0a83a080843e0208154a011d2a08102ae0208154a01010518004])))
  (.fork (.tip (readPivot 424 816 1 1 [] [0xfc0aa3a08083f801f81506c10106ac002])) (.tip (readPivot
  1149 1151 1 1 [] [0x2e030408011f8001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 13 221 1 1 [] [0x1503040800370001])) (.tip (readPivot 1057 239 1 (-1) []
  [0x1040a83a541810468001]))) (.tip (readPivot 1213 1225 1 1 []
  [0x820552804044c200fc09d36541810568002]))) (.fork (.tip (readPivot 537 539 1 1 []
  [0x2e03040800868001])) (.tip (readPivot 634 917 1 1 [] [0x1503040800e50001])))) (.fork (.fork
  (.fork (.tip (readPivot 384 888 1 (-1) [] [0x1502fc0800ddc001])) (.tip (readPivot 314 316 1 1 []
  [0x2e030408004ec001]))) (.tip (readPivot 1046 1049 1 (-1) []
  [0x10409b2a08088f001f8150541010824002]))) (.fork (.tip (readPivot 870 618 1 (-1) []
  [0x40208136541010e000410274d82021bb807e05528040436900fc0a82a080833e01f81507410103f8006,
  0x1040aa3608088])) (.tip (readPivot 1208 1211 1 (-1) []
  [0x3f02a94020225e807e04e9504044a8010409d2a080886a01f81505410110c8004]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 349 490 1 (-1) [] [])) (.tip (readPivot 718 181 1 (-1) []
  [0x3f026ca8202170807e0552804042d100fc0a83a080824c0208136541010468004]))) (.tip (readPivot 73 716 1
  1 [] [0x1503040800b2c001]))) (.fork (.tip (readPivot 786 752 1 (-1) [] [0x1502fc0800bbc001]))
  (.tip (readPivot 983 985 1 1 [] [0x2e03040800f60001])))) (.fork (.fork (.tip (readPivot 63 258 1 1
  [] [0x1503040800404001])) (.tip (readPivot 901 903 1 (-1) [] [0x2e02fc0800e18001]))) (.fork (.tip
  (readPivot 392 1041 1 1 [] [0x1503040801040001])) (.tip (readPivot 320 322 1 (-1) []
  [0x2e02fc0800504001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 411 413 1 (-1) []
  [0x2e02fc0800670001])) (.tip (readPivot 908 698 1 (-1) []
  [0x208154a011b2a081077401f81547411b2a08105c2020815454101084804202a8e8236541020468004]))) (.tip
  (readPivot 582 264 1 1 [0x20813654101020c001]
  [0x46ca820420980820551d046ca8204205008204e9b2a0c086f46c0bf0200107010409b545418100e0005,
  0x7e05528]))) (.fork (.tip (readPivot 1073 1075 1 1 [] [0x2e030408010c8001])) (.tip (readPivot
  1174 1176 1 (-1) [] [0x2e02fc080125c001])))) (.fork (.fork (.fork (.tip (readPivot 626 713 1 (-1)
  [] [0x1502fc0800b20001])) (.tip (readPivot 949 952 1 (-1) [0x20815474101046c001]
  [0x3608086a001f8154a0e8302170807e0541b040423801080aa3a08d95040812600fc0aa50741810468009,
  0x3f0274a820225a807e055150404494010409d545418110a95017e540c104003ba00fc09d]))) (.tip (readPivot 91
  300 1 1 [] [0x15030408004ac001]))) (.fork (.tip (readPivot 79 308 1 1 [] [0x15030408004cc001]))
  (.tip (readPivot 921 924 1 1 [] [0x3f02a8a820221080820541d2a0c087540208154a01010e78003])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 513 516 1 (-1) [] [])) (.tip (readPivot 1096 1067 1 1
  [0x1f813a54101046c001] [0x1d02fc08010a804102a0e9506042e100fc09d36541810498003]))) (.tip (readPivot
  504 506 1 1 [] [0x2e030408007e4001]))) (.fork (.tip (readPivot 440 514 1 (-1)
  [0x1040aa3a080807202081506c10100c8002] [0x5405fa80304e817e0c0040202081547411b50541820574002]))
  (.tip (readPivot 288 760 1 (-1) [] [0x820541d04042385405f950304100048c002])))) (.fork (.fork (.tip
  (readPivot 38 1047 1 (-1) [] [0x1502fc0801058001])) (.tip (readPivot 628 906 1 1 []
  [0x1503040800e24001]))) (.fork (.tip (readPivot 748 692 1 (-1) []
  [0x410274a820225e808205515040449c00fc0aa5008085de01f81365410104cc004])) (.tip (readPivot 743 688 1
  (-1) [] [0x8205515040449701040aa5008085d80208150741010b90003]))))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1 210 1 1 [] [0x1503040800344001])) (.tip (readPivot
  774 738 1 (-1) [] [0x1502fc0800b84001]))) (.tip (readPivot 853 856 1 (-1) []
  [0xfc09d3608085de01f81546c10106ac002]))) (.fork (.tip (readPivot 189 191 1 1 []
  [0x2e030408002f8001])) (.tip (readPivot 916 919 1 (-1) []
  [0x208136541010bbc04102a0a820210f807c055283a0c082ae0208154a010104cc004])))) (.fork (.fork (.fork
  (.tip (readPivot 28 580 1 (-1) [] [])) (.tip (readPivot 778 1014 1 1 [] [0x1503040800fd4001])))
  (.tip (readPivot 845 863 1 (-1) [] []))) (.fork (.tip (readPivot 604 1035 1 1 []
  [0x1503040801028001])) (.tip (readPivot 526 528 1 (-1) [] [0x2e02fc080083c001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 25 576 1 1 [] [0x1040a83608083380208154741010070002])) (.tip
  (readPivot 941 1011 1 1 []
  [0xf002081545410110900410274d82021e0007e0552804043b001040a83a080874e020813a541010e64006,
  0x1040aa3608088]))) (.tip (readPivot 766 859 1 1 [0x2081546c10101e8001]
  [0xa80bf020035a00fc09d546c18107f003f02a941b06041ab00fc09b54541810518004]))) (.fork (.tip
  (readPivot 1143 1145 1 1 [] [0x2e030408011e0001])) (.tip (readPivot 285 446 1 (-1) []
  [0x1040aa3a080846a0208154a01010480002])))) (.fork (.fork (.fork (.tip (readPivot 482 558 1 (-1)
  [0x1f8154741010058001] [0xa80bf3a05f9502fc18008b4001])) (.tip (readPivot 312 678 1 1 []
  [0x7e0551d040421254060a802fcd8182540c1080013b01040a83a54181049804102a94023654102048c007,
  0x10409d3609415040842a00fc0aa2a080879c01f813a6ca830217080]))) (.tip (readPivot 287 289 1 (-1) []
  [0x2e02fc0800480001]))) (.fork (.tip (readPivot 95 347 1 1 [] [0x1503040800568001])) (.tip
  (readPivot 959 961 1 1 [] [0x2e03040800f00001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 374 868 1 (-1) [] [0x1502fc0800d8c001])) (.tip (readPivot 724 702 1 1 []
  [0x1040aa2a080890e01f8150541010830002]))) (.tip (readPivot 215 406 1 1 []
  [0x1f813a6c10106ac03f02a0e823654102055c002]))) (.fork (.tip (readPivot 721 183 1 (-1) [] []))
  (.tip (readPivot 1188 1190 1 1 [] [0x2e03040801294001])))) (.fork (.fork (.fork (.tip (readPivot
  867 612 1 (-1) []
  [0x208136541010df40410274d82021b600820551d040436600fc0a82a080833801f81507410103ec005])) (.tip
  (readPivot 974 977 1 1 []
  [0x6042ec00f80aa365418106a004102a9415060414101040aa5008e95040812e01040aa3a5418104ac00a,
  0x12040410274d82545410210bd5017ea00c13605f9502fc2000f4c04102a940236541020d5403f0274d95,
  0x1f8154a011d36081097001f813a54101]))) (.tip (readPivot 1100 1072 1 1 [] [0x15030408010bc001])))
  (.fork (.tip (readPivot 1029 133 1 (-1) [] [0x820541d040440a00fc09d3608086e40208136541010b20003]))
  (.tip (readPivot 187 804 1 (-1) []
  [0x3f02a8e8202104807e04d95040411d01040aa50080821e01f81546c10102f8004]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 893 1016 1 1 [] [])) (.tip (readPivot 632 912 1 1 []
  [0x1503040800e3c001]))) (.tip (readPivot 260 175 1 (-1) []
  [0xfc09b2a080874e01f8154a01010b2c002]))) (.fork (.tip (readPivot 85 722 1 (-1) []
  [0x1502fc0800b44001])) (.tip (readPivot 410 519 1 (-1) [] [0x1d02fc0800818001])))) (.fork (.fork
  (.tip (readPivot 427 818 1 1 [] [])) (.tip (readPivot 284 286 1 1 [] [0x2e03040800474001])))
  (.fork (.tip (readPivot 423 425 1 (-1) [] [0x2e02fc08006a0001])) (.tip (readPivot 1146 1148 1 (-1)
  [] [0x2e02fc08011ec001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 105 366
  1 1 [] [0x1d030408005b4001])) (.tip (readPivot 1040 640 1 1 []
  [0x7e04e95040439e00fc09b2a0808718020815454101083c003]))) (.tip (readPivot 1004 145 1 (-1) [] [])))
  (.fork (.tip (readPivot 398 1005 1 (-1) [] [0x1502fc0800fb0001])) (.tip (readPivot 532 534 1 (-1)
  [] [0x2e02fc0800854001])))) (.fork (.fork (.fork (.tip (readPivot 378 874 1 (-1) []
  [0x1502fc0800da4001])) (.tip (readPivot 729 843 1 (-1) [0x104080048c001]
  [0x36080896a01f813a5410111f804102a94023a541020e3c03f02a0e9506042d101040a83654181048c005,
  0xfc09d]))) (.tip (readPivot 1043 998 1 (-1) [] [0x10409d3608087d801f81505410107e4002]))) (.fork
  (.tip (readPivot 751 1142 1 (-1) [] [0x10409d2a0808984020815054101127c002])) (.tip (readPivot 979
  982 1 (-1) []
  [0x7a01f813a54101121003f02a9402021ec008204d95040435a01040aa2a080828c020813a5410104cc006,
  0xfc09d3608089]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 226 42 1 (-1) [] [])) (.tip
  (readPivot 662 970 1 (-1) [0x410200114010409d2a08081da01f81505410101d0003]
  [0x1e4807e0541d36542010ea804102a94023a541020e3003e0275415060420c00fc0a836541810480005,
  0x140182740c12a06083]))) (.tip (readPivot 53 235 1 (-1) [] [0x1f813a541010e9c001]))) (.fork (.tip
  (readPivot 348 350 1 (-1) [] [0x2e02fc0800574001])) (.tip (readPivot 650 955 1 1 []
  [0x1b03040800ee8001])))) (.fork (.fork (.tip (readPivot 49 51 1 1 [] [0x2e030408000c8001])) (.tip
  (readPivot 784 749 1 (-1) [] [0x1502fc0800bb0001]))) (.fork (.tip (readPivot 346 500 1 1 []
  [0xfc0aa2a080845a01f813a541010580002])) (.tip (readPivot 307 171 1 (-1) [0xfc08002a8001]
  [0x2256807e0551504042225405fa802fcd817e540bf080015a00fc0aa5008082a8020813a541010538006,
  0x1f81365410112c003f026ca82])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 21 29 1
  (-1) [0x208136541010030001] [0x7e05528046ca8204071007e0541d046ca820406f9b03040800070003])) (.tip
  (readPivot 654 967 1 (-1)
  [0xfc080041c03f026ca820207800820541504040e900fc09d2a08080c802081365410100e8005]
  [0xb2c03f02a8e8250541020824e81826c0bf040011201040aa5054181043c03f02a8d82505410202f800b,
  0x3a0609b02fc1800f1804102a8d9506043c000fc0aa3a541810e2404102a8e9506042d401040a83a54181,
  0x820551d046ca820423c00820551b2a0c087d8a00c1]))) (.tip (readPivot 570 572 1 (-1) []
  [0x2e02fc08008ec001]))) (.fork (.tip (readPivot 1026 642 1 1 []
  [0xfc09b2a080882c01f81505410107d8002])) (.tip (readPivot 938 472 1 1 []
  [0x10409b2a08085a2020813a6c101048c002])))) (.fork (.fork (.fork (.tip (readPivot 564 566 1 (-1) []
  [0x2e02fc08008d4001])) (.tip (readPivot 83 719 1 (-1) [] [0x1502fc0800b38001]))) (.tip (readPivot
  1199 1201 1 (-1) [] [0x2e02fc08012c0001]))) (.fork (.tip (readPivot 44 588 1 1 []
  [0x1f81506c10106880410274a8202080807e04e9b040403200fc0aa3a080805e0208154a0101007c005])) (.tip
  (readPivot 905 696 1 (-1) [] [0xfc0a83a08d9504083aa01040aa50080871801f8150541010830003])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 380 877 1 (-1) [] [0x1502fc0800db0001])) (.tip
  (readPivot 1205 372 1 (-1) []
  [0x1040aa5008e95040842701040aa5008e9b04083d300fc09d3609415040813e010809d365418104b8005,
  0x5405fa80304e817e6c0bf08004b8]))) (.tip (readPivot 329 201 1 (-1) []
  [0x7e04d95040434601040aa50541810574002]))) (.fork (.tip (readPivot 420 422 1 (-1) []
  [0x2e02fc0800694001])) (.tip (readPivot 233 1058 1 (-1) [0x1f813a54101030c001]
  [0x1d03040801084001])))) (.fork (.fork (.tip (readPivot 1192 1195 1 1 [] [0x20815054101127c001]))
  (.tip (readPivot 600 994 1 (-1) [0x1040aa3a080812401f815054101022c002]
  [0xe9004102a8d82505410207d80410274d825054102069404102a94150604038010409d505418100d4008,
  0x20813aa8a830220d9502fc0800f84041027551b06043bd01040aa5074181]))) (.fork (.tip (readPivot 704
  1044 1 (-1) [] [0x1502fc080104c001])) (.tip (readPivot 666 980 1 (-1) []
  [0x1502fc0800f4c001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 560
  563 1 (-1) [] [])) (.tip (readPivot 1152 1154 1 (-1) [] [0x2e02fc0801204001]))) (.tip (readPivot
  873 620 1 (-1) [] [0x7e05528040441301040aa3a0808814020813a6c1010de8003]))) (.fork (.tip (readPivot
  326 486 1 (-1) [] [])) (.tip (readPivot 1037 149 1 (-1) [] [])))) (.fork (.fork (.fork (.tip
  (readPivot 103 363 1 1 [] [0x1d030408005a8001])) (.tip (readPivot 969 972 1 (-1) []
  [0x1f813a5410111f80410274d82545410210a804102a8e95060412601040a83654181048c004]))) (.tip (readPivot
  902 1022 1 1 [] [0x1f815054101043c001]))) (.fork (.tip (readPivot 706 883 1 1 []
  [0x1503040800dc8001])) (.tip (readPivot 708 725 1 (-1) [] [0x1502fc0800b50001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 220 247 1 (-1) [] [0x1040aa3a08081c40208154a0101037c002])) (.tip
  (readPivot 87 295 1 (-1) [] [0x1502fc0800498001]))) (.tip (readPivot 956 958 1 (-1) []
  [0x2e02fc0800ef4001]))) (.fork (.tip (readPivot 36 48 1 1 [0x208136541010054001]
  [0x820541b2a0c0880401f81547411b2a08106de01f81546ca83021b49b02fc08000bc004])) (.tip (readPivot 608
  922 1 (-1) [0x10409d2a080818401f8150541010254002]
  [0x4ea00c13a0609503041800e640410274d95060438900f809d505418107e403f0274d825054102043c006,
  0x82055280474a820420800820541d2a0c087])))) (.fork (.fork (.tip (readPivot 740 686 1 (-1) [] []))
  (.tip (readPivot 421 800 1 1 [] [0x7e04e9b04041f900fc0a836080821e0208154a010102f8003]))) (.fork
  (.tip (readPivot 190 193 1 1 [] [])) (.tip (readPivot 40 1055 1 1 [0x208154741010340001]
  [0x304180107804102a8e9506043b000fc0aa3a6c181082403f02a151d06041f900fc09d546c18102f8006,
  0x1f8154741282a0810848a80c13a06095])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 17
  227 1 1 [] [0x1503040800388001])) (.tip (readPivot 960 1007 1 (-1) []
  [0x410274d820223d80820552804043c301040aa2a080869a01f81506c1010480004]))) (.tip (readPivot 415 602
  1 1 [] [0x3f02a8d82020fb007e04e9b04041a500fc0aa50080807001f81507410100d4004]))) (.fork (.tip
  (readPivot 890 71 1 (-1) [] [0x1040aa5008087d802081545410102f8002])) (.tip (readPivot 291 764 1 1
  [] [0x4102a0d82021aa808204e9b04042e401040a83a080847601f8154a010106a0004])))) (.fork (.fork (.fork
  (.tip (readPivot 1223 1219 1 1 [] [0x2a03040801308001])) (.tip (readPivot 646 950 1 1
  [0x1040800484001] [0x3605f9503041000fd4d8182040076a6c0c12a05f8254741010b70003]))) (.tip (readPivot
  1191 1193 1 1 [] [0x2e030408012a0001]))) (.fork (.tip (readPivot 1071 1128 1 1 []
  [0x7e0551504044bd00fc0aa3a080893801f8154a010110c8003])) (.tip (readPivot 737 684 1 (-1) []
  [0x410274a820221780820551d04042ec01040aa5008085c802081365410104ac004]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 352 355 1 1 [] [])) (.tip (readPivot 732 680 1 (-1) []
  [0xfc0a83a08085c20208136541010498002]))) (.tip (readPivot 270 272 1 1 [] [0x2e0304080043c001])))
  (.fork (.tip (readPivot 165 555 1 (-1) [] [0x1d02fc08008a8001])) (.tip (readPivot 1189 1080 1 1 []
  [0x208154a010112c004102a0a820224f807e04d95040422500fc0aa36080840201f8136541010550005])))) (.fork
  (.fork (.tip (readPivot 928 930 1 1 [] [0x2e03040800e84001])) (.tip (readPivot 460 335 1 (-1)
  [0x1f815454101010c001] [0x1f813aa8a8302111280304d8182540c206a8a82020aeaa03040800538003]))) (.fork
  (.tip (readPivot 542 544 1 1 [] [0x2e0304080087c001])) (.tip (readPivot 334 203 1 1 []
  [0x7e04e9b2a0c08914020813a5410108a804102a94023a5410205955017ea00bf3605f9502fc2000580004,
  0x0]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 19 26 1 (-1) []
  [0x1502fc0800064001])) (.tip (readPivot 121 275 1 (-1)
  [0x8204d9504040f000fc0a82a08081d201f81365410100e8003]
  [0x2a0c087800208154741282a08104126c0c1020011200fc0aa5054181043c04102a8d82505410202f8008,
  0x7e0551d046ca820423c008204e9b2a0c0881a01f81546ca83021f6007e0551b]))) (.tip (readPivot 571 756 1
  (-1) [] [0xfc09b2a080843e01f8154a010107f0002]))) (.fork (.tip (readPivot 616 936 1 (-1) []
  [0x1b02fc0800e9c001])) (.tip (readPivot 954 1090 1 (-1) []
  [0x208154a0101109c03f026ca82021ca007e04e9b040435500fc0a8360808476020815474101035c005])))) (.fork
  (.fork (.fork (.tip (readPivot 417 419 1 1 [] [0x2e03040800688001])) (.tip (readPivot 656 313 1 1
  [0x1f813a541010480001] [0x1040aa5008e9b2a0c1075401f815474a83021c61d02fc08004e0003]))) (.tip
  (readPivot 1063 694 1 (-1) []
  [0x7e04e9b040435a00fc0aa3608083f801f81547411b2a08102ae02081365410104cc004]))) (.fork (.tip
  (readPivot 876 622 1 (-1) []
  [0x3f02a8e8202201007e0551b040437700fc0a83608086de01f8150541010688004])) (.tip (readPivot 5 939 1 1
  [] [0x1b03040800ea8001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 386 891 1 (-1) []
  [0x1502fc0800de8001])) (.tip (readPivot 848 851 1 1 []
  [0x2fc1000d5403f02a941b06041a8010409b54541810504041026d415060413e00fc09b3a5418104b8007,
  0x410274d9506044b800fc0aa5008d9504083d35406095]))) (.tip (readPivot 186 188 1 (-1) []
  [0x2e02fc08002ec001]))) (.fork (.tip (readPivot 895 897 1 1 [] [0x2e03040800e00001])) (.tip
  (readPivot 7 283 1 (-1) [] [0x1b02fc0800468001])))) (.fork (.fork (.tip (readPivot 412 598 1 (-1)
  [] [0xfc09d36080834401f81507410100c8002])) (.tip (readPivot 99 358 1 1 [] [0x1d03040800594001])))
  (.fork (.tip (readPivot 402 428 1 1 [] [0x1b030408006ac001])) (.tip (readPivot 844 846 1 (-1) []
  [0x2e02fc0800d34001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 538 541 1 1 [] []))
  (.tip (readPivot 935 470 1 1 [] [0xa80c13a0609b02fca817e1000754020813a6c1010480002]))) (.tip
  (readPivot 596 1030 1 1 [0x1f81505410100dc001]
  [0x101540182540c104003a1010409d360941504081a201040aa3a09415040819f010409d505418100c8005,
  0x150304080]))) (.fork (.tip (readPivot 1110 1214 1 1 [] [0x15030408012f4001])) (.tip (readPivot
  47 229 1 (-1) []
  [0x1f815054101105803f02a0d82020fb008205515040410701040aa3a080817601f81546c10100e0005])))) (.fork
  (.fork (.fork (.tip (readPivot 343 494 1 1 [] [])) (.tip (readPivot 1013 474 1 (-1) []
  [0x1040aa5008d95040838f00fc0aa50741810b8403f02a0e8236541020b4404102a8e8236541020498007,
  0xfc09d2a080896a01f81545410112500410275515060442a]))) (.tip (readPivot 9 216 1 1 []
  [0x1b0304080035c001]))) (.fork (.tip (readPivot 81 341 1 1 [] [0x1d03040800550001])) (.tip
  (readPivot 926 370 1 1 [] [0xfc0aa5008e9504083ba00fc0aa3a541810468002]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 574 894 1 (-1) [0x1f8150541010044001]
  [0xa00c1020037d00fc09b5054181067003f02a8e8250541020070003])) (.tip (readPivot 1104 1206 1 1
  [0x4102a8a820208f007e0551d2a0c0823601f8154541010418003]
  [0x5005f9b030412a2a08088540208154a0e9508042e101040aa3a6ca8402093007e055283a542010468006,
  0x2a02fc08012d403f02755150604494]))) (.tip (readPivot 520 522 1 1 [] [0x2e03040800824001])))
  (.fork (.tip (readPivot 468 547 1 (-1) [0x1f815474101010c001]
  [0x15017e740bf2a05f8300111280304e81826c0c12a0608454741010574002])) (.tip (readPivot 302 169 1 (-1)
  [] [0x2081365410110d404102a8a820210d0082055283a0c082ae01f8154a010104cc004])))) (.fork (.fork (.tip
  (readPivot 50 231 1 (-1) [] [])) (.tip (readPivot 652 1064 1 1 [] [0x1b0304080109c001]))) (.fork
  (.tip (readPivot 776 741 1 (-1) [] [0x1502fc0800b90001])) (.tip (readPivot 1054 237 1 (-1) []
  [0x8205415040442100fc0aa5008e9504083aa00fc0aa2a080873c020815474101083c004]))))))))))

end KnightMoveScan

end Knot
